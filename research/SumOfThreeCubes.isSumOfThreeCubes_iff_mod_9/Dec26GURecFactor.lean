import Dec26GURecGrowth
import Dec26GridCubic

/-! Complementary factors of a pure cubic element. The argument
works in the power basis even if the cubic algebra is split. -/
namespace ThreeCubesResearch.GURec
open NormGrid

def Factor (n s K : ℤ) : Prop :=
  ∃ U : Vec ℤ, N n U=s ∧ s∣ev K U

variable {n s K R : ℤ}

theorem Factor.unit (n K : ℤ) (hs : s=1 ∨ s= -1) : Factor n s K := by
  refine ⟨⟨s,0,0⟩,?_,?_⟩
  · rcases hs with rfl|rfl <;> simp [N]
  simp [ev]

theorem Factor.sign (h : Factor n s K) : Factor n (-s) K := by
  obtain ⟨U,hn,k,hk⟩ := h
  refine ⟨sc (-1) U,by rw [norm_sc,hn];ring,⟨k,?_⟩⟩
  unfold ev sc at *
  dsimp
  linear_combination -hk

theorem Factor.neg (h : Factor n s K) : Factor (-n) (-s) (-K) := by
  obtain ⟨U,hn,k,hk⟩ := h
  refine ⟨⟨-U.r,U.s,-U.t⟩,?_,⟨k,?_⟩⟩
  · unfold N at *
    dsimp
    linear_combination -hn
  unfold ev at *
  dsimp
  linear_combination -hk

theorem Factor.split (h : Factor n s K) (ne : s≠0) (eq : n-K^3=s*R) :
    ∃ U V : Vec ℤ, N n U=s ∧ N n V=R ∧ mul n U V=thetaSub K ∧
      s∣ev K U ∧ R∣ev K V := by
  obtain ⟨U,hn,hk⟩ := h
  obtain ⟨V,hv⟩ := divides_adjoint (n:=n) (show s∣n-K^3 from ⟨R,eq⟩) hk
  have prod : mul n U V=thetaSub K := by
    apply sc_inj ne
    rw [NormGrid.mul_comm,←mul_sc,←hv,adj_cancel,hn]
  have hn' : N n V=R := by
    apply mul_left_cancel₀ ne
    rw [←hn,←NormGrid.norm_mul,prod,norm_theta,eq,hn]
  refine ⟨U,V,hn,hn',prod,hk,⟨(adj n U).t,?_⟩⟩
  apply mul_left_cancel₀ ne
  have he := congrArg (ev K) hv
  rw [eval_mul] at he
  dsimp [ev,sc,thetaSub] at he
  unfold ev
  linear_combination -he+(adj n U).t*eq

theorem Factor.other (h : Factor n s K) (ne : s≠0) (eq : n-K^3=s*R) :
    Factor n R K := by
  obtain ⟨_,V,_,e,_,_,v⟩ := h.split ne eq
  exact ⟨V,e,v⟩

#print axioms Factor.split
end ThreeCubesResearch.GURec
