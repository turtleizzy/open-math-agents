import Dec30IXGap

/-! Normalization and the common Wronskian factor for the Artin–Schreier polynomial. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]


lemma three (h : ℕ) (hp : p=3*h+1) : ((3:ℕ):k) ≠ 0 := by
  have hh : 3<p := by have := (Fact.out : p.Prime).two_le; omega
  rw [Ne,CharP.cast_eq_zero_iff k p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hh

omit [Fact p.Prime] in
lemma df : derivative (X^p-X:k[X])= -1 := by
  rw [derivative_sub,derivative_X_pow,CharP.cast_eq_zero k p]
  simp

omit [Fact p.Prime] [CharP k p] in
lemma polar {F A B D : k[X]} (he : A^3+B^3=F*D^3) :
    D^2 ∣ 3*A^2*wronskian A B := by
  have hd := congrArg derivative he
  rw [derivative_add, derivative_pow, derivative_pow, derivative_mul, derivative_pow] at hd
  simp only [map_natCast] at hd
  norm_num at hd
  refine ⟨3*F*D*derivative B-B*(derivative F*D+F*3*derivative D),?_⟩
  unfold wronskian
  linear_combination 3*derivative B*he-B*hd

lemma lift_wr [IsAlgClosed k] (h : ℕ) (hp : p=3*h+1) {F A B D : k[X]}
    (he : A^3+B^3=F*D^3) (ha : IsCoprime A D) : D^2 ∣ wronskian A B := by
  have h3 : (3:k) ≠ 0 := by simpa using (three (k:=k) p h hp)
  have hc : IsCoprime (3*A^2) (D^2) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k] at ha ⊢
    intro u
    simpa [h3] using ha u
  exact hc.symm.dvd_of_dvd_mul_left (polar he)

omit [Fact p.Prime] in
lemma coprime [IsAlgClosed k] {A B D : k[X]}
    (he : A^3+B^3=(X^p-X)*D^3) (ha : IsCoprime A D) : IsCoprime A B := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k] at ha ⊢
  intro u
  by_contra! h
  have hd := (ha u).resolve_left (not_ne_iff.mpr h.1)
  have hF : (aeval u) (X^p-X:k[X])=0 := by
    have hh := congrArg (aeval u) he
    rw [map_add,map_pow,map_pow,h.1,h.2,map_mul,map_pow] at hh
    exact (mul_eq_zero.mp (show (aeval u) (X^p-X:k[X])*((aeval u) D)^3=0 by rw [← hh]; simp)).resolve_right (pow_ne_zero _ hd)
  have hh := congrArg derivative he
  rw [derivative_add,derivative_pow,derivative_pow,derivative_mul,df] at hh
  have hz := congrArg (aeval u) hh
  simp only [map_add,map_mul,map_pow,map_neg,map_one,h.1,h.2,hF] at hz
  exact hd (by simpa using hz.symm)

omit [Fact p.Prime] [CharP k p] in
lemma trim [IsAlgClosed k] {F A B D : k[X]} (he : A^3+B^3=F*D^3) (hd : D≠0)
    (hn : ¬ IsCoprime A D) :
    ∃ A' B' D' : k[X], D'≠0 ∧ D'.natDegree<D.natDegree ∧ A'^3+B'^3=F*D'^3 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k] at hn
  push Not at hn
  obtain ⟨u,ha,hd0⟩ := hn
  have hb : (aeval u) B=0 := by
    have hh := congrArg (aeval u) he
    rw [map_add,map_pow,map_pow,map_mul,map_pow,ha,hd0] at hh
    simpa using hh
  have fac (P : k[X]) (h : (aeval u) P=0) : X-C u ∣ P :=
    dvd_iff_isRoot.mpr (show P.eval u=0 from h)
  obtain ⟨a,ea⟩ := fac A ha
  obtain ⟨b,eb⟩ := fac B hb
  obtain ⟨d,ed⟩ := fac D hd0
  have hne : d ≠ 0 := by intro h; simp [ed,h] at hd
  refine ⟨a,b,d,hne,?_,?_⟩
  · rw [ed,natDegree_mul (X_sub_C_ne_zero u) hne,natDegree_X_sub_C]; omega
  · rw [ea,eb,ed,mul_pow,mul_pow,mul_pow,← mul_add,mul_left_comm F] at he
    exact mul_left_cancel₀ (pow_ne_zero 3 (X_sub_C_ne_zero u)) he

#print axioms df
#print axioms polar
#print axioms lift_wr
#print axioms coprime
#print axioms trim

end

end ThreeCubesResearch.IX.AS
