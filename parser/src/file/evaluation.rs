use crate::{Address, Location, Piece, Result, Size, UnsupportedLocation, file::dwarf::Reader};

use gimli::{Encoding, Reader as GimliReader};

pub(crate) fn evaluate<'input, Endian>(
    unit: &gimli::UnitHeader<Reader<'input, Endian>>,
    expression: gimli::Expression<Reader<'input, Endian>>,
    _object_address: bool,
) -> Result<Vec<Piece>>
where
    Endian: gimli::Endianity + 'input,
{
    let encoding = unit.encoding();
    let addr_mask = if encoding.address_size == 8 {
        !0u64
    } else {
        (1 << (8 * u64::from(encoding.address_size))) - 1
    };
    evaluate_simple(expression.0, encoding, addr_mask)
}

fn evaluate_simple<R, Offset>(
    mut bytes: R,
    encoding: Encoding,
    addr_mask: u64,
) -> Result<Vec<Piece>>
where
    R: gimli::Reader<Offset = Offset>,
    Offset: gimli::ReaderOffset,
{
    let mut pieces = Vec::new();
    let mut next_bit_offset = 0;
    let mut add_piece = |pieces: &mut Vec<Piece>,
                         location: Location,
                         location_offset: u64,
                         is_value: bool,
                         bit_size: Size| {
        let bit_offset = next_bit_offset;
        next_bit_offset += bit_size.get().unwrap_or(0);
        pieces.push(Piece {
            bit_offset,
            bit_size,
            location,
            location_offset,
            is_value,
        });
    };

    let mut stack = Vec::new();
    let pop = |stack: &mut Vec<Location>| match stack.pop() {
        Some(value) => Ok(value),
        None => Err(gimli::Error::NotEnoughStackItems),
    };

    let mut location = None;
    while !bytes.is_empty() {
        match gimli::Operation::parse(&mut bytes, encoding)? {
            gimli::Operation::Nop => {}
            gimli::Operation::Register { register } => {
                location = Some((
                    Location::Register {
                        register: register.into(),
                    },
                    false,
                ));
            }
            gimli::Operation::ImplicitValue { .. } => {
                // Unimplemented.
                location = Some((Location::Other(UnsupportedLocation::ImplicitValue), true));
            }
            gimli::Operation::ImplicitPointer { .. } => {
                // Unimplemented.
                location = Some((Location::Other(UnsupportedLocation::ImplicitPointer), false));
            }
            gimli::Operation::StackValue => {
                location = Some((pop(&mut stack)?, true));
            }
            gimli::Operation::EntryValue { expression } => {
                let evaluated = evaluate_simple(expression, encoding, addr_mask)?;
                if evaluated.len() == 1
                    && let Some(piece) = evaluated.first()
                {
                    add_piece(
                        &mut pieces,
                        piece.location,
                        piece.location_offset,
                        piece.is_value,
                        piece.bit_size,
                    );
                } else {
                    // Unimplemented.
                    stack.push(Location::Other(UnsupportedLocation::EntryValue));
                }
            }
            gimli::Operation::ParameterRef { .. } => {
                // Unimplemented.
                stack.push(Location::Other(UnsupportedLocation::ParameterRef));
            }
            gimli::Operation::TypedLiteral { .. } => {
                // Unimplemented.
                stack.push(Location::Other(UnsupportedLocation::TypedLiteral));
            }
            gimli::Operation::PushObjectAddress => {
                // Unimplemented.
                stack.push(Location::Other(UnsupportedLocation::PushObjectAddress));
            }
            gimli::Operation::UnsignedConstant { value } => {
                stack.push(Location::Literal { value });
            }
            gimli::Operation::SignedConstant { value } => {
                stack.push(Location::Literal {
                    value: value as u64,
                });
            }
            gimli::Operation::RegisterOffset {
                register, offset, ..
            } => {
                // TODO: compare this against CFA, and push CfaOffset instead if it matches
                stack.push(Location::RegisterOffset {
                    register: register.into(),
                    offset,
                });
            }
            gimli::Operation::FrameOffset { offset } => {
                stack.push(Location::FrameOffset { offset });
            }
            gimli::Operation::CallFrameCFA => {
                stack.push(Location::CfaOffset { offset: 0 });
            }
            gimli::Operation::Address { address } => {
                stack.push(Location::Address {
                    address: Address::new(address),
                });
            }
            gimli::Operation::AddressIndex { .. } => {
                // Unimplemented.
                stack.push(Location::Other(UnsupportedLocation::AddressIndex));
            }
            gimli::Operation::ConstantIndex { .. } => {
                // Unimplemented.
                stack.push(Location::Other(UnsupportedLocation::ConstantIndex));
            }
            gimli::Operation::TLS => {
                let location = match pop(&mut stack)? {
                    Location::Literal { value } => Location::TlsOffset { offset: value },
                    Location::Other(x) => Location::Other(x),
                    location => {
                        debug!("unsupported TLS: {:?}", location);
                        Location::Other(UnsupportedLocation::TLS)
                    }
                };
                stack.push(location);
            }
            gimli::Operation::Piece {
                size_in_bits,
                bit_offset,
            } => {
                let location = stack.pop().unwrap_or(Location::Empty);
                add_piece(
                    &mut pieces,
                    location,
                    bit_offset.unwrap_or(0),
                    false,
                    Size::new(size_in_bits),
                );
            }
            gimli::Operation::Drop => {
                pop(&mut stack)?;
            }
            gimli::Operation::Swap => {
                let one = pop(&mut stack)?;
                let two = pop(&mut stack)?;
                stack.push(one);
                stack.push(two);
            }
            gimli::Operation::Rot => {
                let one = pop(&mut stack)?;
                let two = pop(&mut stack)?;
                let three = pop(&mut stack)?;
                stack.push(one);
                stack.push(three);
                stack.push(two);
            }
            gimli::Operation::Pick { index } => {
                let index = index as usize;
                if index >= stack.len() {
                    return Err(gimli::Error::NotEnoughStackItems.into());
                }
                let location = stack[stack.len() - index - 1];
                stack.push(location);
            }
            gimli::Operation::PlusConstant { value: constant } => {
                let location = match pop(&mut stack)? {
                    Location::Literal { value } => {
                        let value = value.wrapping_add(constant) & addr_mask;
                        Location::Literal { value }
                    }
                    Location::RegisterOffset { register, offset } => {
                        let offset = ((offset as u64).wrapping_add(constant) & addr_mask) as i64;
                        Location::RegisterOffset { register, offset }
                    }
                    Location::FrameOffset { offset } => {
                        let offset = ((offset as u64).wrapping_add(constant) & addr_mask) as i64;
                        Location::FrameOffset { offset }
                    }
                    Location::CfaOffset { offset } => {
                        let offset = ((offset as u64).wrapping_add(constant) & addr_mask) as i64;
                        Location::CfaOffset { offset }
                    }
                    Location::Other(x) => Location::Other(x),
                    location => {
                        debug!("unsupported PlusConstant: {:?}", location);
                        Location::Other(UnsupportedLocation::PlusConstant)
                    }
                };
                stack.push(location);
            }
            gimli::Operation::Plus => {
                let one = pop(&mut stack)?;
                let two = pop(&mut stack)?;
                match (one, two) {
                    (Location::Other(x), _) | (_, Location::Other(x)) => Location::Other(x),
                    (Location::RegisterOffset { .. }, Location::RegisterOffset { .. }) => {
                        // Seen in practice, but we can't handle this yet.
                        Location::Other(UnsupportedLocation::RegisterOffset)
                    }
                    location => {
                        debug!("unsupported Plus: {:?}", location);
                        Location::Other(UnsupportedLocation::Plus)
                    }
                };
            }
            gimli::Operation::Minus => {
                let one = pop(&mut stack)?;
                let two = pop(&mut stack)?;
                match (one, two) {
                    (Location::Other(x), _) | (_, Location::Other(x)) => Location::Other(x),
                    (Location::RegisterOffset { .. }, Location::RegisterOffset { .. }) => {
                        // Seen in practice, but we can't handle this yet.
                        Location::Other(UnsupportedLocation::RegisterOffset)
                    }
                    (Location::Literal { value }, Location::FrameOffset { offset }) => {
                        Location::FrameOffset {
                            offset: offset - value as i64,
                        }
                    }
                    location => {
                        debug!("unsupported Minus: {:?}", location);
                        Location::Other(UnsupportedLocation::Minus)
                    }
                };
            }
            gimli::Operation::Neg
            | gimli::Operation::Not
            | gimli::Operation::Abs
            | gimli::Operation::Convert { .. }
            | gimli::Operation::Reinterpret { .. } => {
                // Unimplemented unary operations.
                pop(&mut stack)?;
                stack.push(Location::Other(UnsupportedLocation::Unary));
            }
            gimli::Operation::Mul
            | gimli::Operation::Div
            | gimli::Operation::Mod
            | gimli::Operation::Shl
            | gimli::Operation::Shr
            | gimli::Operation::Shra
            | gimli::Operation::And
            | gimli::Operation::Or
            | gimli::Operation::Xor
            | gimli::Operation::Eq
            | gimli::Operation::Ne
            | gimli::Operation::Gt
            | gimli::Operation::Ge
            | gimli::Operation::Lt
            | gimli::Operation::Le => {
                // Unimplemented binary operations.
                pop(&mut stack)?;
                pop(&mut stack)?;
                stack.push(Location::Other(UnsupportedLocation::Binary));
            }
            gimli::Operation::Deref { space, .. } => {
                // Unimplemented.
                pop(&mut stack)?;
                if space {
                    pop(&mut stack)?;
                }
                stack.push(Location::Other(UnsupportedLocation::Deref));
            }
            gimli::Operation::Bra { .. }
            | gimli::Operation::Skip { .. }
            | gimli::Operation::Call { .. } => {
                // Unimplemented.
                // We can't even push Location::Other for Bra.
                // Skip and Call could be implemented if needed.
                return Ok(pieces);
            }
            gimli::Operation::WasmLocal { .. }
            | gimli::Operation::WasmGlobal { .. }
            | gimli::Operation::WasmStack { .. } => {
                // Unimplemented.
                location = Some((Location::Other(UnsupportedLocation::Wasm), false));
            }
        }
        if let Some((location, is_value)) = location {
            if bytes.is_empty() {
                if !pieces.is_empty() {
                    return Err(gimli::Error::InvalidPiece.into());
                }
                add_piece(&mut pieces, location, 0, is_value, Size::none());
            } else {
                match gimli::Operation::parse(&mut bytes, encoding)? {
                    gimli::Operation::Piece {
                        size_in_bits,
                        bit_offset,
                    } => {
                        add_piece(
                            &mut pieces,
                            location,
                            bit_offset.unwrap_or(0),
                            is_value,
                            Size::new(size_in_bits),
                        );
                    }
                    _ => {
                        return Err(gimli::Error::InvalidPiece.into());
                    }
                }
            }
        }
        location = None;
    }
    if pieces.is_empty() {
        if let Some(location) = stack.pop() {
            add_piece(&mut pieces, location, 0, false, Size::none());
        }
    }
    Ok(pieces)
}
