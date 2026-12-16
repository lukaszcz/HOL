signature SmtBitBlastProve =
sig
  type context
  val new_context_with_bit_conversion : (Conv.conv -> Conv.conv) -> context
  (* Shares the same bounded cache; leaves Boolean solving to the caller. *)
  val convert_atomic : context -> Conv.conv
  val prove_boolean : context -> Conv.conv
  val convert : context -> Conv.conv
  val prove : context -> Conv.conv
end
