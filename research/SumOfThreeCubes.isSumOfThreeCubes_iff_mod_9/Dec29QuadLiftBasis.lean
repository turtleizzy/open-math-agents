import Dec29QuadLiftDet

/-! A basis of two short independent directions tangent simultaneously to both points modulo the supported part. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D : ℤ} {A : Vec}

theorem Good.basis (h : Good n D A) :
    ∃ U V : Vec, Pair A U V ∧ ∀ t : ℤ, t^2-disc D ∣
      polar U (point n D A t)+t*polar V (point n D A t) := by
  obtain ⟨a,b,x⟩ := (gradient_int (δ:=disc D) (n:=n) (D:=D) (A:=A) (axis n D A)).linear
  obtain ⟨c,d,y⟩ := (gradient_int (δ:=disc D) (n:=n) (D:=D) (A:=A) (base A)).linear
  refine ⟨_,_,h.pair.change (h.det x y),?_⟩
  intro t
  rw [mix_polar,mix_polar]
  have u := (x t).dvd
  have v := (y t).dvd
  obtain ⟨k,u⟩ := u
  obtain ⟨l,v⟩ := v
  refine ⟨l*(a+t*b)-k*(c+t*d),?_⟩
  linear_combination (a+t*b)*v-(c+t*d)*u

theorem Good.bounded (h : Good n D A) :
    ∃ C : ℤ, 0< C ∧ ∀ (B : ℕ) (t : ℤ),
      0< B → (B:ℤ)∣t^2-disc D →
        ∃ H J : Vec, Pair A H J ∧ Box (C*B.sqrt) H ∧ Box (C*B.sqrt) J ∧
          (B:ℤ)∣polar H (point n D A t) ∧ (B:ℤ)∣polar J (point n D A t) := by
  obtain ⟨U,V,p,q⟩ := h.basis
  obtain ⟨C,c,u⟩ := p.two (negative h.big)
  exact ⟨C,c,fun B t pos d => u _ t _ pos d (d.trans (q t))⟩

#print axioms Good.basis
#print axioms Good.bounded

end ThreeCubesResearch.QuadLift
