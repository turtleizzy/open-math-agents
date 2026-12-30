import Dec30NXTorRatios

/-! Alternating the two conics gives independent choices of the two negative ratios outside finite sets. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

abbrev Test := ℤ → ℤ → ℤ → ℤ → Prop

structure Stable (P : Test) : Prop where
  swap : ∀ {a b c d}, P a b c d → P b a c d
  turn : ∀ {a b c d}, P a b c d → P c b a d
  neighborhood : ∀ {a b c d}, P a b c d →
    ∃ M : ℤ, M≠0 ∧ ∀ A B C D, M ∣ A-a → M ∣ B-b → M ∣ C-c → M ∣ D-d → P A B C D

variable {n a b c d : ℤ} {P : Test}

theorem Mixed.avoid (p : Mixed n a b c d) (hn : n≠0) (V : Stable P) (hp : P a b c d)
    (bad : Finset ℚ) :
    ∃ A B C D, Mixed n A B C D ∧ P A B C D ∧ A*D<0 ∧
      rat D C=rat d c ∧ rat D A ∉ bad := by
  obtain ⟨M,hm,hM⟩ := V.neighborhood hp
  obtain ⟨H,hH⟩ := exists_int_gt (∑ r ∈ bad, |recover n (rat d c) r|)
  obtain ⟨A,B,C,D,q,e,i,j,k,l,high⟩ := p.through hn hm H
  have hh := hM _ _ _ _ i j k l
  have cn := (p.row.nz p.dn).2.2
  have Cn := (q.row.nz q.dn).2.2
  have eq : rat D C=rat d c := by
    unfold rat
    field_simp
    exact_mod_cast ((mul_comm _ _).trans e).trans (mul_comm _ _)
  have test (r : ℚ) (hr : recover n (rat D C) r=(C:ℚ)) : r ∉ bad := by
    intro f
    rw [eq] at hr
    have lim := Finset.single_le_sum (f:=fun r => |recover n (rat d c) r|)
      (fun _ _ => abs_nonneg _) f
    rw [hr] at lim
    exact not_lt_of_ge ((lim.trans hH.le)) (by exact_mod_cast high)
  rcases q.brother with h|h
  · exact ⟨A,B,C,D,q,hh,h,eq,test _ (q.coord hn)⟩
  exact ⟨B,A,C,D,q.swap,V.swap hh,h,eq,test _ (q.swap.coord hn)⟩

def Many (f : ℚ → Prop) := ∀ bad : Finset ℚ, ∃ r : ℚ, r ∉ bad ∧ f r

def Grid (n : ℤ) (P : Test) :=
  Many (fun s => s<0 ∧ Many (fun r => r<0 ∧
    ∃ A B C D, Mixed n A B C D ∧ P A B C D ∧ A*D<0 ∧ rat D C=s ∧ rat D A=r))

theorem grid_of (p : Mixed n a b c d) (hn : n≠0) (V : Stable P) (hp : P a b c d) :
    Grid n P := by
  intro bad
  obtain ⟨A,B,C,D,q,h,hA,_,away⟩ := p.avoid hn V hp bad
  refine ⟨rat D A,away,rat_neg hA,?_⟩
  intro forbidden
  obtain ⟨i,j,k,l,r,w,hi,eq,z⟩ := (q.turn hA).avoid hn V (V.turn h) forbidden
  exact ⟨rat l i,z,rat_neg hi,i,j,k,l,r,w,hi,eq,rfl⟩

theorem grid (hn : n≠0) : Grid n (fun _ _ _ _ => True) := by
  obtain ⟨a,b,c,d,p,_⟩ := start hn
  exact grid_of p hn ⟨by tauto,by tauto,by intros;exact ⟨1,by decide,by tauto⟩⟩ trivial

#print axioms Mixed.avoid
#print axioms grid_of
#print axioms grid
end Toric

end ThreeCubesResearch.NX
