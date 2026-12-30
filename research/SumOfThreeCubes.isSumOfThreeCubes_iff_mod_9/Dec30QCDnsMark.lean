import Dec30QCDnsPrimitive

/-! Put the slope numerator in an arbitrary good residue class with a primitive norm pair. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def tight (n : ℤ) := 3*base n
def mesh (n : ℤ) (M : ℕ) := tight n*M

theorem tight_cop (hn : IsCoprime (M:ℤ) (630*n)) : IsCoprime (M:ℤ) (tight n) :=
  (cp_three hn).mul_right (hn.of_mul_right_left.mul_right hn.of_mul_right_right.pow_right)

theorem mesh_pos (hn : n ≠ 0) (hm : M ≠ 0) : 0 < mesh n M := by
  unfold mesh tight base
  positivity

theorem blend (a b : ℤ) (hc : IsCoprime c d) :
    ∃ z : ℤ, z ≡ a [ZMOD c] ∧ z ≡ b [ZMOD d] := by
  obtain ⟨u,v,r⟩ := hc
  exact ⟨a+u*c*(b-a),Int.modEq_iff_dvd.mpr ⟨u*(a-b),by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(b-a),by linear_combination (a-b)*r⟩⟩

theorem norm_congr (n : ℤ) (f : u ≡ a [ZMOD d]) (g : v ≡ b [ZMOD d]) :
    n*(u^3+n^2*v^3) ≡ n*(a^3+n^2*b^3) [ZMOD d] :=
  ((f.pow 3).add ((g.pow 3).mul_left _)).mul_left _

structure Mark (n k u v : ℤ) (M : ℕ) : Prop where
  cop : IsCoprime u v
  unit : u ≡ 1 [ZMOD tight n]
  prescribed : n*(u^3+n^2*v^3) ≡ 3*k [ZMOD (M:ℤ)]
  start : ∃ b i, Sft.Rule n b i ∧ v ≡ b [ZMOD tight n]

theorem admiss_pair (hn : IsCoprime (M:ℤ) (630*n)) (hk : IsCoprime (M:ℤ) k)
    (f : u ≡ 1 [ZMOD tight n]) (g : n*(u^3+n^2*v^3) ≡ 3*k [ZMOD (M:ℤ)])
    (p : ℕ) (hp : p.Prime) (d : (p:ℤ) ∣ mesh n M) (a : (p:ℤ) ∣ u) (b : (p:ℤ) ∣ v) :
    False := by
  have w := Nat.prime_iff_prime_int.mp hp
  rcases w.dvd_or_dvd d with d|d
  · apply w.not_isUnit
    have e := d.trans (Int.modEq_iff_dvd.mp f)
    exact isUnit_of_dvd_one (by simpa using dvd_add e a)
  have e := d.trans (Int.modEq_iff_dvd.mp g)
  have h : (p:ℤ) ∣ n*(u^3+n^2*v^3) := dvd_mul_of_dvd_right (dvd_add
    (a.trans (dvd_pow_self u (by decide : 3≠0)))
    (dvd_mul_of_dvd_right (b.trans (dvd_pow_self v (by decide : 3≠0))) _)) _
  have k' : (p:ℤ) ∣ 3*k := by simpa using dvd_add e h
  exact w.not_isUnit (((cp_three hn).mul_right hk).isUnit_of_dvd' d k')

#print axioms tight_cop
#print axioms admiss_pair

end Dns

end ThreeCubesResearch.QC
