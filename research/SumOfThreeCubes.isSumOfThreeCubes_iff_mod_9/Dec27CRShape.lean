import Dec27CREdge

/-! A Laurent sextic has exponents from -3 to 3, stored with offset 3.
The Newton edge at value zero can only have the two displayed shapes
if all heights are in one nonzero residue class modulo three. -/

namespace ThreeCubesResearch.CubicReturn

variable {s : Finset ℕ} {f : ℕ → ℤ} {e p q : ℤ} {i j : ℕ}

structure Shape (s : Finset ℕ) (f : ℕ → ℤ) (e : ℤ) : Prop where
  left : 0 ∈ s
  right : 6 ∈ s
  bound : ∀ k ∈ s, k ≤ 6
  nd : ¬ 3 ∣ e
  residue : ∀ k ∈ s, 3 ∣ f k + e

structure Edge (s : Finset ℕ) (f : ℕ → ℤ) (i j : ℕ) (p q : ℤ) : Prop where
  mem : i ∈ s
  mem' : j ∈ s
  before : i < j
  pos : 0 < q
  hi : height 3 f p q i = 0
  hj : height 3 f p q j = 0
  low : Lowest 3 s f p q j

theorem Edge.pattern (h : Edge s f i j p q) (g : Shape s f e) :
    (i=1 ∧ j=4) ∨ (i=2 ∧ j=5) := by
  have a := h.hi
  have b := h.hj
  have c := h.pos.ne'
  unfold height at a b
  norm_num at a b
  have rel : f i*((j:ℤ)-3)=f j*((i:ℤ)-3) := by
    apply mul_left_cancel₀ c
    linear_combination ((j:ℤ)-3)*a - ((i:ℤ)-3)*b
  obtain ⟨u,hu⟩ := g.residue i h.mem
  obtain ⟨v,hv⟩ := g.residue j h.mem'
  have dv : 3∣e*((j:ℤ)-i) :=
    ⟨u*((j:ℤ)-3)-v*((i:ℤ)-3),by
      linear_combination ((j:ℤ)-3)*hu - ((i:ℤ)-3)*hv - rel⟩
  have d := (Int.prime_three.dvd_or_dvd dv).resolve_left g.nd
  have ie : i ≠ 3 := by
    intro ei
    have zi : f i = 0 := by exact (mul_eq_zero.mp (show q*f i=0 by simpa [ei] using a)).resolve_left c
    have := g.nd
    omega
  have je : j ≠ 3 := by
    intro ej
    have zj : f j = 0 := by exact (mul_eq_zero.mp (show q*f j=0 by simpa [ej] using b)).resolve_left c
    have := g.nd
    omega
  have o := h.before
  have m := g.bound j h.mem'
  have r : ¬(i=0 ∧ j=6) := by
    rintro ⟨rfl,rfl⟩
    norm_num at rel
    have := g.nd
    omega
  omega

theorem Edge.only (h : Edge s f i j p q) (g : Shape s f e) (k : ℕ)
    (sk : k ∈ s) (hk : height 3 f p q k=0) : k=i ∨ k=j := by
  have A := h.pattern g
  rcases lt_trichotomy k j with l|rfl|l
  · have D := (show Edge s f k j p q from ⟨sk,h.mem',l,h.pos,hk,h.hj,h.low⟩).pattern g
    omega
  · exact Or.inr rfl
  have lo : Lowest 3 s f p q k := by
    intro b sb
    rw [hk,←h.hj]
    exact h.low b sb
  have D := (show Edge s f j k p q from ⟨h.mem',sk,l,h.pos,h.hj,hk,lo⟩).pattern g
  omega

theorem Edge.unique (h : Edge s f i j p q) (g : Shape s f e)
    {u v : ℕ} {a b : ℤ} (h' : Edge s f u v a b) : i=u ∧ j=v := by
  have A := h.pattern g
  have B := h'.pattern g
  have hep : a*q=p*b := by
    have low (k : ℕ) (sk : k ∈ s) (hk : height 3 f p q k=0) :
        0 ≤ (a*q-p*b)*((k:ℤ)-3) := by
      have l := h'.low k sk
      rw [h'.hj] at l
      have z := mul_nonneg h.pos.le l
      unfold height at z hk
      norm_num at z hk
      linear_combination z + b*hk
    have r := low i h.mem h.hi
    have t := low j h.mem' h.hj
    rcases A with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at r t <;> omega
  have same (k : ℕ) (hk : height 3 f p q k=0) : height 3 f a b k=0 := by
    apply (mul_eq_zero.mp (show q*height 3 f a b k=0 by
      unfold height at *
      linear_combination b*hk + ((k:ℤ)-3)*hep)).resolve_left h.pos.ne'
  have r := h'.only g i h.mem (same i h.hi)
  have t := h'.only g j h.mem' (same j h.hj)
  omega

#print axioms Edge.unique
end ThreeCubesResearch.CubicReturn
