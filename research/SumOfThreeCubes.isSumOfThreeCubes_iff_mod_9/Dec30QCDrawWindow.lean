import Dec30QCDrawCross

/-! Classification of short line vectors by their exact common factor. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

variable {q g D : ℕ} {a b a' b' : ℤ} {v : Vec}

noncomputable def Window (D g : ℕ) : Finset Vec :=
  Fintype.piFinset fun _ : Fin 3 => Icc (-(↑(D/g):ℤ)) (↑(D/g):ℤ)

theorem inside (h : sz v ≤ (D:ℤ)) : v ∈ Window D 1 := by
  rw [Window,Fintype.mem_piFinset]
  intro i
  simpa only [Nat.div_one,mem_Icc] using abs_le.mp ((coord v i).trans h)

theorem window (h : g ≤ D) : (Window D g).card * g^2 ≤ (3*D)^3 := by
  have e : (Window D g).card = (D/g+1+D/g)^3 := by
    rw [Window,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
    congr 1
    generalize D/g = n
    omega
  have t : (D/g+1+D/g)*g ≤ 3*D := by
    rw [add_mul,add_mul,one_mul]
    have := Nat.div_mul_le_self D g
    omega
  rw [e]
  by_cases p : g = 0
  · simp [p]
  calc
    _ ≤ (D/g+1+D/g)^3 * g^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left t _

def Slice (q g : ℕ) (v : Vec) (a b : ℤ) : Prop :=
  let u := (g:ℤ) • v
  line q a b u ∧ (q:ℤ).gcd (u 2) = g

theorem Slice.same (hq : 0 < q) (x : Slice q g v a b) (y : Slice q g v a' b') :
    a ≡ a' [ZMOD (↑(q/g):ℤ)] ∧ b ≡ b' [ZMOD (↑(q/g):ℤ)] := by
  let u := (g:ℤ) • v
  have pair {i : Fin 3} {z t : ℤ}
      (e : (q:ℤ) ∣ u i-z*u 2) (f : (q:ℤ) ∣ u i-t*u 2) :
      z ≡ t [ZMOD (↑(q/g):ℤ)] := by
    have h := Int.ModEq.cancel_right_div_gcd (show 0 < (q:ℤ) by positivity)
      ((Int.modEq_iff_dvd.mpr e).trans (Int.modEq_iff_dvd.mpr f).symm)
    rwa [Int.natCast_ediv,← x.2]
  obtain ⟨s,t⟩ := line_iff.mp x.1
  obtain ⟨e,f⟩ := line_iff.mp y.1
  exact ⟨pair s e,pair t f⟩

theorem narrow (hq : 0 < q) (h : ¬ Wide q a b D) :
    ∃ g ∈ q.divisors, g ≤ D ∧ ∃ v ∈ Window D g, Slice q g v a b := by
  unfold Wide at h
  push Not at h
  obtain ⟨u,lu,nu,su⟩ := h
  let g := (q:ℤ).gcd (u 2)
  have p : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by positivity)
  have pg : 0 < (g:ℤ) := by positivity
  have d : (g:ℤ) ∣ q := Int.gcd_dvd_left ..
  have f : (g:ℤ) ∣ u 2 := Int.gcd_dvd_right ..
  have all : ∀ i, (g:ℤ) ∣ u i := by
    obtain ⟨r,s⟩ := line_iff.mp lu
    intro i
    fin_cases i
    · exact (dvd_sub_left (dvd_mul_of_dvd_right f a)).mp (dvd_trans d r)
    · exact (dvd_sub_left (dvd_mul_of_dvd_right f b)).mp (dvd_trans d s)
    exact f
  choose v hv using all
  have E : (g:ℤ) • v = u := funext fun i => (hv i).symm
  have nv : v ≠ 0 := fun z => nu (by rw [← E,z,smul_zero])
  rw [← E,sc_sz,abs_of_pos pg] at su
  have sm : sz v ≤ (↑(D/g):ℤ) := by
    rw [Int.natCast_ediv,Int.le_ediv_iff_mul_le pg,mul_comm]
    exact su.le
  refine ⟨g,Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp d,hq.ne'⟩,?_,v,?_,?_⟩
  · have := sz_pos nv
    have : (g:ℤ) ≤ g * sz v := le_mul_of_one_le_right pg.le (by omega)
    omega
  · rw [Window,Fintype.mem_piFinset]
    intro i
    exact mem_Icc.mpr (abs_le.mp ((coord v i).trans sm))
  simp only [Slice,E]
  exact ⟨lu,rfl⟩

#print axioms window
#print axioms Slice.same
#print axioms narrow

end Draw

end ThreeCubesResearch.QC
