import SquarefreeCubicCongruences

/-! # Positive squarefree values in a prescribed unit class

A unimodular change of variables places the box used by the squarefree sieve
inside a region where the value is positive and grows with the parameter.
-/
namespace ThreeCubesResearch.SquarefreeCubicPositive

open PrimeDenominatorForms SquarefreeCubicCongruences

private theorem positive_shear {a b c d : ℤ} (ha : 0 < a) (cop : IsCoprime a d) :
    ∃ t B C D : ℤ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ IsCoprime a D ∧
      ∀ x y : ℤ, form a B C D x y = form a b c d (x+t*y) y := by
  let k := |b| + |c| + |d| + 2
  let t := a*k
  have hk : 1 ≤ k := by dsimp [k]; linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have ha1 : 1 ≤ a := by omega
  have kt : k ≤ t := le_mul_of_one_le_left (by omega) ha1
  have ht : 1 ≤ t := hk.trans kt
  have at₁ : t ≤ a*t := le_mul_of_one_le_left (by omega) ha1
  let e := a*t+b
  have he : |c| + |d| + 1 ≤ e := by
    dsimp only [e]; dsimp only [k] at kt; linarith [neg_abs_le b]
  have he0 : 0 ≤ e := by linarith [abs_nonneg c, abs_nonneg d]
  have et : e ≤ e*t := le_mul_of_one_le_right he0 ht
  let f := e*t+c
  have hf : |d| + 1 ≤ f := by dsimp only [f]; linarith [neg_abs_le c]
  have hf0 : 0 ≤ f := by linarith [abs_nonneg d]
  have ft : f ≤ f*t := le_mul_of_one_le_right hf0 ht
  refine ⟨t, e+2*a*t, f+e*t+a*t^2, f*t+d, by positivity, by positivity, ?_, ?_, ?_⟩
  · linarith [neg_abs_le d]
  · obtain ⟨x,y,h⟩ := cop
    refine ⟨x-y*k*((a*t+b)*t+c),y,?_⟩
    dsimp only [f,e,t]
    linear_combination h
  · intro x y
    dsimp only [form,f,e]
    ring

private theorem positive_leading {a b c d : ℤ} (ha : 0 < a) (cop : IsCoprime a d)
    (nozero : ∀ x y : ℤ, y ≠ 0 → form a b c d x y ≠ 0) {N : ℕ} (hN : 0 < N)
    (U L : ℕ) (unit : IsCoprime (N : ℤ) (form a b c d U 0)) :
    ∃ x y : ℤ, IsCoprime x y ∧ (L : ℤ) < form a b c d x y ∧
      Squarefree (form a b c d x y).natAbs ∧
      (form a b c d x y : ZMod N) = (form a b c d U 0 : ℤ) ∧
      ∀ p : ℕ, p.Prime → p ≤ L → ¬(p : ℤ) ∣ form a b c d x y := by
  obtain ⟨t,B,C,D,hB,hC,hD,hcop,ident⟩ := positive_shear ha cop
  have irr := irred_of_nonzero ha.ne' (a := a) (b := B) (c := C) (d := D)
    (fun x y hy => (ident x y).symm ▸ nozero (x+t*y) y hy)
  have u0 : IsCoprime (N : ℤ) (form a B C D U 0) := by simpa [ident] using unit
  obtain ⟨u,v,hu,_,_,_,uclass,vclass,uv,_,sq,rough⟩ :=
    in_progression a B C D ha.ne' hcop irr hN U 0 u0 L
  have huv : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.mpr uv
  have primitive : IsCoprime ((u : ℤ)+t*v) (v : ℤ) := by
    obtain ⟨s,w,h⟩ := huv
    exact ⟨s,w-s*t,by linear_combination h⟩
  have hu1 : (1 : ℤ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
  have lower : (u : ℤ) ≤ form a B C D u v := by
    have cube := le_self_pow₀ hu1 (by decide : 3 ≠ 0)
    have ac := le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ (u:ℤ)^3) (by omega : 1 ≤ a)
    dsimp only [form]
    linarith [show (0 : ℤ) ≤ B*(u:ℤ)^2*v by positivity,
      show (0 : ℤ) ≤ C*u*(v:ℤ)^2 by positivity, show (0 : ℤ) ≤ D*(v:ℤ)^3 by positivity]
  have cls := form_congr (a := a) (b := B) (c := C) (d := D) uclass vclass
  have large : (L:ℤ) < u := by exact_mod_cast hu
  refine ⟨(u:ℤ)+t*v,v,primitive,?_,?_,?_,?_⟩
  · rw [← ident]; exact large.trans_le lower
  · rwa [← ident]
  · simpa only [ident, Nat.cast_zero, mul_zero, add_zero] using cls
  · intro p hp hL; rw [← ident]; exact rough p hp hL

/-- An arbitrarily large positive squarefree value in the class of the
leading coefficient, with every prime divisor above the prescribed bound. -/
theorem at_endpoint {a b c d : ℤ} (ha : a ≠ 0) (cop : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) {N : ℕ} (hN : 0 < N)
    (unit : IsCoprime (N : ℤ) a) (L : ℕ) :
    ∃ x y : ℤ, IsCoprime x y ∧ (L : ℤ) < form a b c d x y ∧
      Squarefree (form a b c d x y).natAbs ∧ (form a b c d x y : ZMod N) = a ∧
      ∀ p : ℕ, p.Prime → p ≤ L → ¬(p : ℤ) ∣ form a b c d x y := by
  have nozero := SquarefreeCubicParameters.integer_value_ne_zero ha irr
  rcases lt_or_gt_of_ne ha with neg | pos
  · let : NeZero N := ⟨hN.ne'⟩
    let U := (-1 : ZMod N).val
    have haveU : (U : ZMod N) = -1 := ZMod.natCast_zmod_val _
    have flip (x y : ℤ) : form (-a) b (-c) d x y = form a b c d (-x) y := by unfold form; ring
    have cls : (form (-a) b (-c) d U 0 : ZMod N) = a := by simp [form,haveU]; ring
    have negleft {m n : ℤ} (h : IsCoprime m n) : IsCoprime (-m) n := by
      obtain ⟨s,t,eq⟩ := h; exact ⟨-s,t,by linear_combination eq⟩
    have unit' : IsCoprime (N : ℤ) (form (-a) b (-c) d U 0) := by
      apply (ZMod.coe_int_isUnit_iff_isCoprime ..).1
      rw [cls]; exact (ZMod.coe_int_isUnit_iff_isCoprime ..).2 unit
    obtain ⟨x,y,prim,large,sq,cl,rough⟩ :=
      positive_leading (a := -a) (b := b) (c := -c) (d := d) (by omega)
        (negleft cop) (fun x y hy => (flip x y).symm ▸ nozero (-x) y hy)
        hN U L unit'
    exact ⟨-x,y,negleft prim,flip x y ▸ large,flip x y ▸ sq,
      flip x y ▸ cl.trans cls,flip x y ▸ rough⟩
  · obtain ⟨x,y,prim,large,sq,cls,rough⟩ := positive_leading pos cop nozero hN 1 L
      (by simpa [form] using unit)
    exact ⟨x,y,prim,large,sq,by simpa [form] using cls,rough⟩

#print axioms at_endpoint
end ThreeCubesResearch.SquarefreeCubicPositive
