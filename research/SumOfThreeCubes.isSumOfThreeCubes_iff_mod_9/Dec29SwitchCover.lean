import Dec29SwitchBin

/-! Simultaneous selection at every prime of the fixed progression step. -/
namespace ThreeCubesResearch.Switch

open Finset

variable {E Y L : ℕ}

theorem cover (e : 0< E) (y : 1< Y) (L : ℕ) :
    ∃ S : Finset ℕ, S.card≤(L+1)^E ∧
      ∀ G : ℕ, 0< G → G≤ Y^L →
      ∃ d ∈ S, ∃ g w : ℕ, G=d*g*w ∧ E.Coprime g ∧ w≤ Y^E := by
  induction E using Nat.strong_induction_on with
  | h E ih =>
    by_cases u : E=1
    · subst E
      exact ⟨{1},by simp,fun G _ _ => ⟨1,by simp,G,1,by simp,by simp,by simpa using y.le⟩⟩
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd u
    obtain ⟨b,eq⟩ := h
    have bp : 0< b := Nat.pos_of_ne_zero (by intro w;rw [w,mul_zero] at eq;omega)
    have bs : b< E := by rw [eq];nlinarith [hp.one_lt]
    obtain ⟨S,s,f⟩ := bin hp y L
    obtain ⟨W,w,g⟩ := ih b bs bp
    let m (v : ℕ × ℕ) := v.1*v.2
    refine ⟨(S ×ˢ W).image m,card_image_le.trans ?_,fun G z t => ?_⟩
    · rw [card_product]
      exact (Nat.mul_le_mul s w).trans ((pow_succ' (L+1) b).symm.le.trans
        (Nat.pow_le_pow_right (by omega) bs))
    obtain ⟨d,hd,c,v,a,k,r⟩ := f G z t
    have cp : 0< c := Nat.pos_of_ne_zero (by intro l;rw [l,mul_zero,zero_mul] at a;omega)
    have l : c∣G := by rw [a];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨j,hj,h,w',a',k',r'⟩ := g c cp ((Nat.le_of_dvd z l).trans t)
    have l' : h∣c := by rw [a'];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine ⟨d*j,mem_image.mpr ⟨(d,j),mem_product.mpr ⟨hd,hj⟩,rfl⟩,h,w'*v,
      by rw [a,a'];ring,?_,?_⟩
    · rw [eq];exact (k.of_dvd_right l').mul_left k'
    · exact (Nat.mul_le_mul r' r).trans ((pow_succ Y b).symm.le.trans
        (Nat.pow_le_pow_right (by omega) bs))

#print axioms cover

end ThreeCubesResearch.Switch
