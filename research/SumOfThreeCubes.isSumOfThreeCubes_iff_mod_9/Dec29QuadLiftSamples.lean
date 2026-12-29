import Dec29QuadLiftClasses

/-! A constant independent of the modulus and of the lifted root. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D : ℤ} {A : Vec}

theorem height {M C : ℤ} {q B : ℕ} (p : 0< M) (u : 0< q) (v : 0< B) :
    M+(q:ℤ)*(C*B.sqrt)+q*(C*B.sqrt)≤(M+2*C)*q*B.sqrt := by
  have r : 1≤(q:ℤ) := by omega
  have s : 1≤(B.sqrt:ℤ) := by exact_mod_cast Nat.sqrt_pos.mpr v
  have e := le_mul_of_one_le_right p.le (one_le_mul_of_one_le_of_one_le r s)
  linarith

theorem Good.samples (h : Good n D A) :
    ∃ C : ℤ, 0< C ∧ ∀ (q g B : ℕ) (t : ℤ), Cut D q g B → D∣t-1 → (B:ℤ)∣t^2-disc D →
      ∃ T : Vec, Classes n D A g B t T ∧
        (q:ℤ)^2∣cube T-n ∧ Box (C*q*B.sqrt) T ∧ polar T A=n*D^2 := by
  obtain ⟨M,p,z⟩ := Box.bound A
  obtain ⟨C,c,k⟩ := h.bounded
  refine ⟨M+2*C,by positivity,?_⟩
  intro q g B t l v w
  obtain ⟨U,V,a,b,d,x,y⟩ := k B t l.bp w
  obtain ⟨i,r⟩ := l.power
  obtain ⟨T,o,s,j,m,f⟩ := h.single (h.chord v) (by exact_mod_cast l.gp)
    (by exact_mod_cast l.bp) l.dg r z a b d x y
  rw [l.int_eq] at j m
  have u : 0< q := l.eq ▸ Nat.mul_pos l.gp l.bp
  exact ⟨T,⟨o,s⟩,j,fun i => (m i).trans (height p u l.bp),f⟩

#print axioms height
#print axioms Good.samples

end ThreeCubesResearch.QuadLift
