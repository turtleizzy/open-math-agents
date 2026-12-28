import Dec28SixField
import Dec28SixBase

/-! A parameter row valid at every prime divisor it introduces. -/
namespace ThreeCubesResearch.Sixth

def T (n j : ℤ) := n*(798*j)^3
def A (n j : ℤ) := 2268*T n j
def B (n j : ℤ) := 114^3*T n j^2-1
def W (n j : ℤ) := B n j*coeff (A n j) (B n j)

variable {n j : ℤ} {p : ℕ}

theorem row_unit (n j : ℤ) : IsCoprime (A n j) (B n j) := by
  refine ⟨331955736336*n*j^3,-1,?_⟩
  unfold A B T
  ring

theorem no_common (hp : p.Prime) (hw : (p:ℤ)∣W n j) : ¬(p:ℤ)∣A n j := by
  intro ha
  have hb : ¬(p:ℤ)∣B n j :=
    fun h => (Nat.prime_iff_prime_int.mp hp).not_isUnit ((row_unit n j).isUnit_of_dvd' ha h)
  have d := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hw).resolve_left hb
  have e := dvd_sub (dvd_pow ha (by decide : 6≠0)) d
  exact hb ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (by simpa [coeff] using e))

theorem away (hp : p.Prime) (hw : (p:ℤ)∣W n j) :
    ¬ (p:ℤ)∣114*n*(798*j) := by
  apply mt (fun h => dvd_trans h (show 114*n*(798*j) ∣ A n j from ?_))
  · exact no_common hp hw
  refine ⟨2268*7*798*j^2,?_⟩
  unfold A T
  ring

theorem prime_cube (hp : p.Prime) (hw : (p:ℤ)∣W n j) :
    ∃ y : ZMod p, y^3=n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := CRSplit.cast_ne (away hp hw)
  rw [Int.cast_mul,Int.cast_mul] at h
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hw
  unfold W coeff at he
  rw [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_pow] at he
  apply from_cube (t:=(T n j:ZMod p)) (v:=((798*j:ℤ):ZMod p))
    (by unfold T;push_cast;rfl) (right_ne_zero_of_mul h)
  apply detect (a:=(A n j:ZMod p)) (b:=(B n j:ZMod p))
    (by unfold A;push_cast;rfl) (by unfold B;push_cast;ring)
    (CRSplit.cast_ne (no_common hp hw)) _ he
  exact_mod_cast left_ne_zero_of_mul (left_ne_zero_of_mul h)

#print axioms prime_cube

end ThreeCubesResearch.Sixth
