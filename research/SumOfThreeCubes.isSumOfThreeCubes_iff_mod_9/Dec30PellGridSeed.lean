import Dec30NXJGrid

/-! One nontrivial Pell unit can preserve a prescribed open set of primitive points at a fixed signed level. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

structure Seed (n : ℤ) (P : Test) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ
  K : ℤ
  U : ℤ
  V : ℤ
  nz : n≠0
  start : Mixed n a b c d
  neg : u<0
  pos : 0< v
  frame : v*d=u*c
  kn : K≠0
  stay : ∀ A B C D, K ∣ A-a → K ∣ B-b → K ∣ C-c → K ∣ D-d → P A B C D ∧ D≠0
  norm : U^2-discr u v*V^2=1
  hU : 2*ell u v*v*(n*K) ∣ U-1
  hV : 2*ell u v*v*(n*K) ∣ V
  vn : V≠0

theorem prepare (hn : n≠0) (s : Stable P) {a b c d : ℤ}
    (b0 : Mixed n a b c d) (t : P a b c d) : Nonempty (Seed n P) := by
  obtain ⟨u,v,hu,hv,e⟩ := b0.frame
  obtain ⟨M,hm,m⟩ := s.neighborhood t
  let K := M*(2*d)
  have dn := b0.dn
  have kn : K≠0 := by unfold K; positivity
  have l := ell_ne u v hu hv
  have dp : 0< discr u v := mul_pos hv l
  have r : 2*ell u v*v*(n*K)≠0 := by positivity
  obtain ⟨U,V,h,iu,iv,big⟩ := NX.Toric.unit hu.ne hv.ne' rfl dp r (le_refl (0:ℤ))
  refine ⟨⟨a,b,c,d,u,v,K,U,V,hn,b0,hu,hv,e,kn,?_,h,iu,iv,abs_pos.mp big⟩⟩
  intro A B C D hA hB hC hD
  have dk : M ∣ K := dvd_mul_right _ _
  refine ⟨m A B C D (dk.trans hA) (dk.trans hB) (dk.trans hC) (dk.trans hD),?_⟩
  rintro rfl
  have dd : 2*d ∣ d := by
    simpa using (dvd_mul_left (2*d) M).trans hD
  obtain ⟨j,hj⟩ := dd
  have f : (1:ℤ)=2*j := by
    apply mul_left_cancel₀ dn
    linear_combination hj
  omega

#print axioms prepare

end ThreeCubesResearch.PellGrid
