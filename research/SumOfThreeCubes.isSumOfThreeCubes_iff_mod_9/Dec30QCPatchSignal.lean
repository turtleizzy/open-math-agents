import Dec30QCPatchIntegral

/-! Three independent small linear congruences determine the rational center by Cramer’s rule. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec} {a b x y : ℤ}

structure Signal (T : ℕ → Vec) (H : ℕ) (K : ℤ) (u : Vec) (a : ℤ) : Prop where
  coef : sz u ≤ K
  value : |a| ≤ K
  match_all : ∀ m : ℕ, 0 < m → m ≤ H → (m:ℤ) ∣ a-dot u (T m)

def center (u v w : Vec) (a b c : ℤ) : Vec :=
  a • cross v w+b • cross w u+c • cross u v

theorem center_dot (u v w : Vec) (a b c : ℤ) :
    dot u (center u v w a b c)=det u v w*a ∧
    dot v (center u v w a b c)=det u v w*b ∧
    dot w (center u v w a b c)=det u v w*c := by
  simp [dot,center,cross,det]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

theorem Signal.tests (e : Signal T H K U a) (f : Signal T H K V b)
    (g : Signal T H K W c) : Tests T (det U V W) (center U V W a b c) 1 H := by
  intro m p h i
  simp only [Nat.cast_one,one_mul]
  rw [show center U V W a b c i-det U V W*T m i=
    (a-dot U (T m))*cross V W i + (b-dot V (T m))*cross W U i +
      (c-dot W (T m))*cross U V i by
    fin_cases i <;> simp [center,dot,cross,det] <;> ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (e.match_all m p h) _)
    (dvd_mul_of_dvd_left (f.match_all m p h) _)) (dvd_mul_of_dvd_left (g.match_all m p h) _)

theorem Signal.bounds (e : Signal T H K U a) (f : Signal T H K V b) (g : Signal T H K W c) :
    |det U V W| ≤ 6*K^3 ∧ sz (center U V W a b c) ≤ 6*K^3 := by
  have h := (sz_nonneg U).trans e.coef
  have n := sz_nonneg U
  have m := sz_nonneg V
  have o := sz_nonneg W
  have z (u v : Vec) {x : ℤ} (a : sz u ≤ K) (b : sz v ≤ K) (d : |x| ≤ K) :
      sz (x • cross u v) ≤ 2*K^3 := by
    rw [sc_sz]
    have p := sz_nonneg u
    have q := sz_nonneg v
    apply (mul_le_mul d (cross_sz u v) (sz_nonneg _) h).trans
    rw [show 2*K^3=K*(2*K*K) by ring]
    gcongr
  constructor
  · apply (det_sz _ _ _).trans
    rw [show 6*K^3=6*K*K*K by ring]
    have := e.coef
    have := f.coef
    have := g.coef
    gcongr
  · apply (add_sz _ _).trans
    apply (add_le_add ((add_sz _ _).trans (add_le_add (z V W f.coef g.coef e.value)
      (z W U g.coef e.coef f.value))) (z U V e.coef f.coef g.value)).trans
    exact le_of_eq (by ring)

#print axioms Signal.tests
#print axioms Signal.bounds

end
end Patch

end ThreeCubesResearch.QC
