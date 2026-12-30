import Dec30IXTieScale

/-! The four-pair identity and interval comparisons used to exclude a middle tie. -/
namespace ThreeCubesResearch.IX.Tie

section
variable {R : Type*} [CommRing R]

def cross (x y : R × R) : R := x.2 * y.1 - x.1 * y.2
def lin (u v : R) (x : R × R) : R := u * x.1 + v * x.2

theorem four_pairs (p q s t : R × R) (u v : R) :
    lin u v p * lin u v q * cross s t =
      lin u v s * lin u v t * cross p q -
      lin u v p * lin u v s * cross t q -
      lin u v q * lin u v t * cross p s := by
  unfold lin cross
  ring

end

variable {l m a b W L M c d p q U V S T K r : ℝ}

/-- All nine differences between an upper and a lower endpoint of the
shifted support intervals lie below the shift. -/
theorem shifted_ranges (h : Region l m a b W L M c d p q U V S T K r)
    (hgap : 2*(3+r+K-p-q) < 3*(W+r-p-q)) :
    ∃ y : ℝ, 0 < y ∧ 2*y < W+r-p-q ∧
      max (a+U-y) (max (-b+q+T+y) T) -
        min (a-p-S-y) (min (-b-V+y) (-S)) < y := by
  obtain ⟨y,h0,h1,h2,h3,h4,h5,h6,h7⟩ := prime_opening h hgap
  obtain ⟨_,_,_,_,_,hst,_,_,_,_,ha,hb,_⟩ := region_bounds h
  have h8 := h.width
  have h9 := h.sl
  have h10 := h.tr
  have h11 : a+b = 3 := by linarith only [h.aeq,h.beq,h.sum]
  refine ⟨y,h0,h6,?_⟩
  rw [sub_lt_comm,lt_min_iff,lt_min_iff]
  simp only [sub_lt_iff_lt_add,max_lt_iff]
  repeat' constructor
  all_goals linarith

/-- The boundary has the profiles of the five-block test up to the
common translation l−1/2. Exponents are given in units of e/6. -/
theorem five_ranges (h : Region l m a b W L M c d p q U V S T K r)
    (hgap : 3*(W+r-p-q) ≤ 2*(3+r+K-p-q)) :
    ∃ x H : ℝ, -1 < H ∧ H < 1 ∧ 6*(W+r-p-q) = 20 ∧
      6*(a-p-S+x) = 7 ∧ 6*(a+U+x) = 15 ∧
      6*(-b-V+x) = -15 ∧ 6*(-b+q+T+x) = -7 ∧
      6*(-S+x) = -2+H ∧ 6*(T+x) = 2+H := by
  obtain ⟨hw,hp,hq,_,_,hu,hv,_,hr,hs,ht,hl,hm⟩ := boundary h hgap
  have h1 := h.sum
  have ha := h.aeq
  have hb := h.beq
  refine ⟨l-1/2,3-6*l,?_⟩
  repeat' constructor
  all_goals linarith

#print axioms four_pairs
#print axioms shifted_ranges
#print axioms five_ranges

end ThreeCubesResearch.IX.Tie
