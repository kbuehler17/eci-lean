import ECI.M6
import ECI.S6

/-! M(6) = 16: the maximum size of an even-cycle-intersecting family in S_6 is 16.
Lower bound: the explicit family `S6fam`. Upper bound: `M6_le` (halving to A_6 and a
kernel-checked clique search, no `native_decide`). -/

open Equiv Finset

namespace ECI

theorem M6_eq_16 :
    (∃ F : Finset (Perm (Fin 6)), IsECI F ∧ F.card = 16) ∧
    ∀ F : Finset (Perm (Fin 6)), IsECI F → F.card ≤ 16 :=
  ⟨⟨S6fam, S6_eci, S6_card⟩, fun F hF => M6_le F hF⟩

end ECI
