import Dec27IndexDescent

/-! A factor of degree prime to three on a polynomial cube row forces
a rational representation with two coordinates equal. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

noncomputable section

def Repeated (n : ℚ) : Prop := ∃ a b : ℚ, 2*a^3+b^3=n
def weights (n : ℚ) : Fin 3 → ℚ := ![2,1,-n]
def diagonal (i j : Fin 3) : ℚ := if j=i then 1 else 0

variable {n : ℚ}

theorem empty_diag (hn : ¬Repeated n) : EmptyForm (weights n) diagonal := by
  intro a h
  have he : 2*a 0^3+a 1^3=n*a 2^3 := by
    simp [diagonal,Fin.sum_univ_three,weights] at h
    linarith only [h]
  have hz : a 2=0 := by
    by_contra h2
    exact hn ⟨a 0/a 2,a 1/a 2,by field_simp; linear_combination he⟩
  rw [hz] at he
  have hx : a 0=0 := by
    by_contra h0
    have h1 : -a 1≠0 := by
      rw [neg_ne_zero]
      intro e
      rw [e] at he
      exact pow_ne_zero 3 h0 (by linarith only [he])
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _
      h0 h0 h1 (by linarith only [he])
  have hy : a 1=0 := by
    rw [hx] at he
    by_contra h1
    exact pow_ne_zero 3 h1 (by linarith only [he])
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem diag_value (n : ℚ) (A B D : ℚ[X]) :
    form (weights n) diagonal ![A,B,D]=2*A^3+B^3-C n*D^3 := by
  simp [form,lin,diagonal,weights,Fin.sum_univ_three,map_ofNat]
  ring

theorem degree_closed (hn : ¬Repeated n) {A B D L : ℚ[X]}
    (hc : IsCoprime L D) (hd : L ∣ 2*A^3+B^3-C n*D^3) :
    3 ∣ L.natDegree := by
  by_contra h
  obtain ⟨p,hp,hr,hdeg⟩ := prime_factor h
  have hit : Hit (weights n) diagonal p ![A,B,D] := by
    refine ⟨by rw [diag_value]; exact hr.trans hd,2,?_⟩
    change ¬ p ∣ D
    exact fun e => hp.not_isUnit (hc.isUnit_of_dvd' hr e)
  exact hdeg (three_dvd (empty_diag hn) hp hit)

theorem row_factor (hn : ¬Repeated n) {U Z L : ℚ[X]}
    (hd : L ∣ 4*(C n-Z^3)-U^3) :
    3 ∣ L.natDegree := by
  have hc : IsCoprime L (2 : ℚ[X]) := by
    refine ⟨0,C (1/2),?_⟩
    rw [zero_mul,zero_add,show (2 : ℚ[X]) = C (2 : ℚ) by rw [map_ofNat],←map_mul]
    norm_num
  apply degree_closed (A:=U) (B:=2*Z) hn hc
  refine dvd_trans hd ⟨-2,?_⟩
  ring

#print axioms degree_closed
#print axioms row_factor

end
end ThreeCubesResearch.CubicIndex
