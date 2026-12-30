import Dec30NXTorOrbit

/-! Every nonzero integer has a mixed-sign primitive point, with unbounded primitive lifts through it at all fixed precisions. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

structure Mixed (n a b c d : ℤ) : Prop where
  row : Row n a b c d
  pr : Primitive a b c
  dn : d≠0
  sign : c*d<0

variable {n a b c d : ℤ}

theorem start (hn : n≠0) : ∃ a b c d, Mixed n a b c d ∧ IsCoprime b c := by
  obtain ⟨a,b,c,d,p,h,dn⟩ := every_level n
  have cp := h.symm
  exact ⟨a,c,b,d,⟨⟨by linear_combination p.level,by linear_combination p.cube⟩,
    primitive cp,(dn hn).1,(dn hn).2⟩,cp⟩

theorem Mixed.frame (p : Mixed n a b c d) :
    ∃ u v : ℤ, u<0 ∧ 0<v ∧ v*d=u*c := by
  rcases mul_neg_iff.mp p.sign with h|h
  · exact ⟨d,c,h.2,h.1,mul_comm _ _⟩
  exact ⟨-d,-c,by omega,by omega,by ring⟩

theorem Mixed.through (p : Mixed n a b c d) (hn : n≠0) {M : ℤ} (hm : M≠0) (H : ℤ) :
    ∃ A B C D : ℤ, Mixed n A B C D ∧ c*D=d*C ∧
      M ∣ A-a ∧ M ∣ B-b ∧ M ∣ C-c ∧ M ∣ D-d ∧ H < |C| := by
  obtain ⟨u,v,hu,hv,e⟩ := p.frame
  obtain ⟨A,B,C,D,r,q,dn,eq,ha,hb,hc,hd,big⟩ :=
    orbit p.row p.dn p.pr hn hu hv e hm H
  have cn := (r.nz dn).2.2
  have s : C*D<0 := by
    apply neg_of_mul_neg_right _ hv.le
    rw [show v*(C*D)=C*(v*D) by ring,eq,show C*(u*C)=u*C^2 by ring]
    exact mul_neg_of_neg_of_pos hu (by positivity)
  refine ⟨A,B,C,D,⟨r,q,dn,s⟩,?_,ha,hb,hc,hd,big⟩
  apply mul_left_cancel₀ hv.ne'
  linear_combination c*eq-C*e

theorem supply (hn : n≠0) :
    ∃ a b c d : ℤ, Mixed n a b c d ∧ IsCoprime b c ∧
      ∀ M : ℤ, M≠0 → ∀ H : ℤ, ∃ A B C D : ℤ, Mixed n A B C D ∧ c*D=d*C ∧
      M ∣ A-a ∧ M ∣ B-b ∧ M ∣ C-c ∧ M ∣ D-d ∧ H < |C| := by
  obtain ⟨a,b,c,d,p,cp⟩ := start hn
  exact ⟨a,b,c,d,p,cp,fun _ hm H => p.through hn hm H⟩

#print axioms start
#print axioms Mixed.through
#print axioms supply
end Toric

end ThreeCubesResearch.NX
