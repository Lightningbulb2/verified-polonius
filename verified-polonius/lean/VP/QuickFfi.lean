/-
# Calling the quick check from C or Rust

Trusted glue, like `Ffi.lean`.
-/
import VP.Quick

namespace VP.Ffi

/-- What the quick check says about an outline, see `Outline.lean`, and `accept` in `Quick.lean`. -/
@[export vp_accept]
def acceptRaw (outline : ByteArray) (conditions : Bool) : Bool := Quick.accept ⟨outline⟩ conditions

end VP.Ffi
