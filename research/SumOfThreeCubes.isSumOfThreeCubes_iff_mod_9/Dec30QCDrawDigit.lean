import Dec30QCDrawRest

/-! Slope samples and the unused digits in one residue class. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m}

namespace Pack

variable (K : Pack A) {L d : ℕ}

def S (d : ℕ) := d / d.gcd K.M

theorem sp (hd : 0 < d) : 0 < K.S d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d K.M)) (Nat.gcd_pos_of_pos_left _ hd)

theorem sd (dl : d ∣ L) : K.S d ∣ L :=
  dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d K.M)) dl

theorem digit_mul (dl : d ∣ L) : L / K.S d * d = L * d.gcd K.M := by
  calc
    _ = L / K.S d * (K.S d * d.gcd K.M) := by rw [S,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    _ = _ := by rw [← mul_assoc,Nat.div_mul_cancel (K.sd dl)]

def digit (hd : 0 < d) (dl : d ∣ L) (j : Fin L) : Fin (L/K.S d) :=
  ⟨j.val / K.S d,(Nat.div_lt_iff_lt_mul (K.sp hd)).mpr (by
    rw [Nat.div_mul_cancel (K.sd dl)]
    exact j.isLt)⟩

theorem recover {u : ℤ} {x y : Fin L} (hd : 0 < d) (dl : d ∣ L)
    (h : u+(K.M:ℤ)*x.val ≡ u+(K.M:ℤ)*y.val [ZMOD (d:ℤ)])
    (e : K.digit hd dl x = K.digit hd dl y) : x=y := by
  have f := Int.ModEq.cancel_left_div_gcd (show 0 < (d:ℤ) by positivity)
    (Int.ModEq.add_left_cancel' _ h)
  rw [Int.gcd_natCast_natCast,← Int.natCast_ediv,Int.natCast_modEq_iff] at f
  have E : x.val / K.S d = y.val / K.S d := congrArg Fin.val e
  change x.val % K.S d = y.val % K.S d at f
  apply Fin.ext
  rw [← Nat.mod_add_div x.val (K.S d),f,E,Nat.mod_add_div]

abbrev Sample (L : ℕ) := K.Base × Fin L × Fin L

variable {K}

namespace Plan

variable (w : K.Plan)

def u (x : K.Sample L) := w.a x.1 + (K.M:ℤ)*x.2.1.val
def v (x : K.Sample L) := w.b x.1 + (K.M:ℤ)*x.2.2.val

theorem shift (x : K.Sample L) : Fits A K.G (w.u x) (w.v x) := by
  apply (w.fits x.1).shift
  · rw [u,Int.modEq_iff_dvd,add_sub_cancel_left,M]
    push_cast
    exact dvd_mul_right _ _
  rw [v,Int.modEq_iff_dvd,add_sub_cancel_left,M]
  push_cast
  exact dvd_mul_right _ _

theorem lookup (x : K.Sample L) (p : K.P) :
    ((w.u x:ZMod p.val),(w.v x:ZMod p.val)) = (x.1 p).val := by
  have d : p.val ∣ K.M := dvd_mul_of_dvd_right (dvd_prod_of_mem id p.property) _
  have z : (K.M:ZMod p.val)=0 := (ZMod.natCast_eq_zero_iff ..).mpr d
  rw [← w.read]
  simp [u,v,z]

theorem shared {x y : K.Sample L}
    (h : w.u x ≡ w.u y [ZMOD (d:ℤ)] ∧ w.v x ≡ w.v y [ZMOD (d:ℤ)]) :
    ∀ p ∈ K.rest d, x.1 p=y.1 p := by
  intro p ep
  have t := Int.natCast_dvd_natCast.mpr (show p.val ∣ d from (mem_filter.mp ep).2)
  apply Subtype.ext
  rw [← w.lookup,← w.lookup]
  exact Prod.ext ((ZMod.intCast_eq_intCast_iff ..).mpr (h.1.of_dvd t))
    ((ZMod.intCast_eq_intCast_iff ..).mpr (h.2.of_dvd t))

#print axioms recover
#print axioms shared
#print axioms shift

end Plan

end Pack

end Draw

end ThreeCubesResearch.QC
