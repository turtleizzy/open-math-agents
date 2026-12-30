import Dec30STTranslate
import Dec26MAHallField

/-! At least a twenty-sixth of the parameters satisfy both cubic tests. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

variable {x y r s : ZMod p}

theorem many (u : 3*k+1=p) (n : 0< e) (q : 1000000*e^2< p)
    (i : x≠0) (l : y≠0) (j : r≠0) (h : s≠0) (v : r≠s) :
    p ≤ 26*(successes k (valid (bin x r e) (bin y s e)) (bin x r e) (bin y s e)).card := by
  have w : e≤ e^2 := by nlinarith
  have b : e< p := by omega
  have c := simple_product n b i l j v 1
  rw [pow_one] at c
  have a := fraction u n q (valid (bin x r e) (bin y s e)) (bin x r e) (bin y s e)
    (bin_degree _ _ _) (bin_degree _ _ _)
    (simple_translate n b i j) (simple_translate n b l h) c (simple_product n b i l j v 2)
    (fun _ t => (valid_mem t).2)
  have m := valid_card (bin_ne n i r) (bin_ne n l s) (bin_degree _ _ _) (bin_degree _ _ _)
  omega

theorem pair (u : 3*k+1=p) (n : 0< e) (q : 1000000*e^2< p)
    (i : x≠0) (l : y≠0) (j : r≠0) (h : s≠0) (v : r≠s) :
    ∃ z a b : ZMod p, z≠0 ∧ a≠0 ∧ b≠0 ∧
      x*(z^e-r)=a^3 ∧ y*(z^e-s)=b^3 := by
  have m := many u n q i l j h v
  obtain ⟨z,t⟩ := Finset.card_pos.mp (show
    0 < (successes k (valid (bin x r e) (bin y s e)) (bin x r e) (bin y s e)).card by omega)
  obtain ⟨w,c,d⟩ := mem_filter.mp t
  obtain ⟨zn,fn,gn⟩ := valid_mem w
  have := hp.out.two_le
  obtain ⟨a,ha⟩ := MAHall.cube_of_pow (by omega : p-1=3*k) (by omega) c
  obtain ⟨b,hb⟩ := MAHall.cube_of_pow (by omega : p-1=3*k) (by omega) d
  refine ⟨z,a,b,zn,?_,?_,?_,?_⟩
  · intro e'
    exact fn (by rw [←ha,e']; simp)
  · intro e'
    exact gn (by rw [←hb,e']; simp)
  · rw [ha,bin_eval]
  rw [hb,bin_eval]

#print axioms many
#print axioms pair

end ThreeCubesResearch.ST
