import Dec29StrideTail
import Dec29StrideRate
import Dec29RadixRigidity

/-! A coherent row with surplus at each prime has a planar tail unless an integral point is already given. -/
namespace ThreeCubesResearch.Stride

open XS

variable {s : Path} {n : ℤ} {J L : ℕ}

structure Precise (s : Path) (n : ℤ) : Prop where
  dyad : ∃ J : ℕ, Rate s n 2 1 J ∧ ∀ j ≥ J, Width (4*j) (s.T j)
  other : ∀ p : ℕ, p.Prime → ∃ e J : ℕ, Rate s n p e J

theorem height (z : ℤ) : ∃ k : ℕ, Bits k z := by
  obtain ⟨k,e⟩ := pow_unbounded_of_one_lt |z| (by decide : (1:ℤ)<2)
  exact ⟨k,e.le⟩

theorem ready (a : Precise s n) (hn : ¬Represented n) : ∃ J, Ready s n J := by
  obtain ⟨I,r,b⟩ := a.dyad
  obtain ⟨t,nt⟩ := height n
  let J := I+1000000000000*(t+1)
  have iJ : I≤ J := by unfold J;omega
  refine ⟨J,by unfold J;omega,fun h => hn ⟨0,0,0,by simp [h]⟩,
    fun j hj => nt.mono (by unfold J at *;omega),
    fun j _ e => hn ⟨s.T j 0,s.T j 1,s.T j 2,sub_eq_zero.mp e⟩,
    fun j hj => b j (iJ.trans hj),?_,?_,?_⟩
  · intro j hj
    simpa using r.width j (iJ.trans hj)
  · intro j hj
    have u := r.power j (iJ.trans hj)
    have v := r.surplus j (iJ.trans hj)
    simp only [Nat.cast_ofNat,Nat.div_one] at u v
    unfold Deep
    rw [two_mul,pow_add]
    exact (mul_dvd_mul u (dvd_refl _)).trans v
  · intro j hj k hk
    apply Deep.third_unit
    simpa [Deep] using r.contact (iJ.trans hj) hk

theorem Ready.active (w : Ready s n J) (L : ℕ) :
    ∃ j ≥ L, s.step j≠0 := by
  by_contra g
  push Not at g
  have := w.large
  let i := max L J
  have ij : J≤ i := le_max_right _ _
  have il : L≤ i := le_max_left _ _
  have h := w.gap ij (show i<8*i+1 by omega) (fun t it _ => g t (by omega))
  omega

theorem Ready.nearby (w : Ready s n J) (h : J≤ L)
    (many : ∀ B, ∃ i ≥ B, ∃ j ≥ B, cross (s.step i) (s.step j)≠0) :
    ∃ i ≥ L, ∃ j, i< j ∧ j≤8*i ∧ cross (s.step i) (s.step j)≠0 := by
  obtain ⟨a,ha,b,hb,d⟩ := many L
  obtain ⟨i,j,li,ij,_,e,z,_⟩ := last_turn (k:=a+b+1) ha hb (by omega) (by omega) d
  exact ⟨i,li,j,ij,w.gap (h.trans li) ij z,e⟩

#print axioms ready
#print axioms Ready.nearby

end ThreeCubesResearch.Stride
