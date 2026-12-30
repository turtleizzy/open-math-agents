import Dec30QCLocalSupport

/-! The final height contradiction works also for coordinate planes and repeated squares. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem clash (nc : ∀ z : ℤ, z^3 ≠ n) (pa : 0 < a) (deep : 1000000*a ≤ b)
    (s : Guide n t p b (4*a) W U) (k : ¬ Track p (b+1) W V)
    (near : Near p b V U) (e : Touch n t p b W v V P E) (d : ∀ j, (p:ℤ)^b ∣ v j)
    (support : ∃ N : Vec, v=cross W N ∧ ∀ j, W j=0 → N j=0) (wv : dot W v=0) (nz : v ≠ 0) (g : Box p (b+(b+a+3)) v) : False := by
  have hp := s.hn.prime
  have pp := hp.pos
  have p1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  have y : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨R,h,r⟩ := descaling hp d g
  obtain ⟨A,D,C,B⟩ := s.recover (by omega) (by omega : 60*(4*a)+(b-240*a) ≤ b) (by omega)
  have nR : R ≠ 0 := fun f => nz (by rw [h,f,smul_zero])
  have rw0 : polar R A=0 := by
    apply C.normal
    rw [h,MeshContact.dot_scale] at wv
    exact (mul_eq_zero.mp wv).resolve_left y
  have rw1 : polar R P=0 := by
    apply (mul_eq_zero.mp (show (p:ℤ)^b*polar R P=0 from ?_)).resolve_left y
    have u := e.tangent
    rw [h,show polar ((p:ℤ)^b • R) P=(p:ℤ)^b*polar R P by simp [polar];ring] at u
    exact u
  have bd : 1000 ≤ (p:ℤ)^(250*a) := by
    have z : (1000:ℤ) ≤ (2:ℤ)^10 := by decide
    exact (z.trans (pow_le_pow_left₀ (by decide) (by exact_mod_cast hp.two_le) 10)).trans
      (pow_le_pow_right₀ p1.le (by omega))
  have wa := B.near.trans ((near.down (by omega : b-240*a ≤ b)).scale D).symm
  have we := e.close.down (by omega : b-240*a ≤ b+1)
  have z : ∀ j, A j=0 → P j=0 := by
    obtain ⟨N,rfl,s0⟩ := support
    exact C.support s0 nz e.tangent
  have gap := Local.separation nc bd (B.fa.mono (by omega)).size z C.dn e.en C.level e.level
    (tangent_plane e C) nR rw0 rw1 (distinct e hp C k) (e.cop hp (b-240*a)) (wa.chord we)
  apply gap.not_gt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right r.size (by positivity))
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ p1 (by omega)

#print axioms clash

end
end Local

end ThreeCubesResearch.QC
