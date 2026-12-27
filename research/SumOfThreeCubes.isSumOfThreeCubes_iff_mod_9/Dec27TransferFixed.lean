import Dec27TransferMark

/-! One cofactor for arbitrarily large cube bases, even with forced divisors on both sides. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b J K : ℤ} {B : Eis}

theorem frequent {R : ℤ → ℤ → Prop} {N : ℤ}
    (h : ∀ L : ℤ, ∃ d Y : ℤ, 0<d ∧ d≤N ∧ L<Y ∧ R d Y) :
    ∃ d : ℤ, ∀ L : ℤ, ∃ Y : ℤ, L<Y ∧ R d Y := by
  by_contra! hn
  let I := ↥(Finset.Icc 1 N)
  choose l hl using hn
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun i : I => l i.val)
  obtain ⟨d,Y,hd,hb,hy,hr⟩ := h L
  let i : I := ⟨d,Finset.mem_Icc.mpr ⟨by omega,hb⟩⟩
  have le : l d≤L := hL ⟨i,rfl⟩
  exact hl d Y (le.trans_lt hy) hr

theorem Supply.unbounded (s : Supply b P M K) (r : Range b P M) (h : Level b)
    (hj : Good b P J) (hb : Good b P B.norm) :
    ∃ d : ℤ, J∣d ∧ d∣J*K ∧ Good b P d ∧
      ∀ L : ℤ, ∃ Y : ℤ, L<Y ∧ ∃ C : Eis, B∣C ∧ Marked b P M Y d C := by
  let R (d Y : ℤ) := J∣d ∧ d∣J*K ∧ ∃ C : Eis, B∣C ∧ Marked b P M Y d C
  have h0 (L : ℤ) : ∃ d Y : ℤ, 0<d ∧ d≤J*K ∧ L<Y ∧ R d Y := by
    obtain ⟨Y,hy,w,e⟩ := inputs r h ((hj.mul s.good).mul hb) L
    obtain ⟨d,hd,dv,C,hc,m⟩ := transfer r s hj hb w e
    exact ⟨d,Y,m.cofactor.pos,Int.le_of_dvd (hj.mul s.good).pos dv,hy,hd,dv,C,hc,m⟩
  obtain ⟨d,hd⟩ := frequent h0
  obtain ⟨_,_,hj',dv,_,_,m⟩ := hd 0
  refine ⟨d,hj',dv,m.cofactor,?_⟩
  intro L
  obtain ⟨Y,hy,_,_,w⟩ := hd L
  exact ⟨Y,hy,w⟩

theorem fixed_cofactor (r : Range b P M) (h : Level b) :
    ∃ d : ℤ, Good b P d ∧ ∀ L : ℤ, ∃ Y : ℤ, L<Y ∧ ∃ C : Eis, Marked b P M Y d C := by
  obtain ⟨K,s⟩ := supply r
  obtain ⟨d,_,_,hd,w⟩ := s.unbounded (B:=1) r h (Good.one b P) (by simpa using Good.one b P)
  refine ⟨d,hd,?_⟩
  intro L
  obtain ⟨Y,hy,C,_,m⟩ := w L
  exact ⟨Y,hy,C,m⟩

#print axioms Supply.unbounded
#print axioms fixed_cofactor

end ThreeCubesResearch.ResidualTransfer
