import Dec27TransferDelta

/-! The scalar choices for all admissible classes at the ramified prime. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def Level (b : ℤ) := b%9=0 ∨ b%9=3 ∨ b%9=7 ∨ b%9=8

def Scalar (b x : ℤ) := ∃ a e : ℤ, a^3-b*e^3 ≡ x [ZMOD 9]

variable {b x y F Y : ℤ} {T : Eis}

theorem Scalar.one (b : ℤ) : Scalar b 1 := ⟨1,0,by simp⟩

theorem Scalar.neg (h : Scalar b x) : Scalar b (-x) := by
  obtain ⟨a,e,h⟩ := h
  exact ⟨-a,-e,by rw [show (-a)^3-b*(-e)^3= -(a^3-b*e^3) by ring];exact h.neg⟩

theorem minus_two (h : b%9=3 ∨ b%9=7 ∨ b%9=8) : Scalar b (-2) := by
  rcases h with h|h|h
  · exact ⟨1,1,by unfold Int.ModEq;norm_num;omega⟩
  · exact ⟨0,-1,by unfold Int.ModEq;norm_num;omega⟩
  · exact ⟨-1,-1,by unfold Int.ModEq;norm_num;omega⟩

theorem cube27 (h : x ≡ y [ZMOD 9]) : x^3 ≡ y^3 [ZMOD 27] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  exact Int.modEq_iff_dvd.mpr ⟨k*x^2+9*k^2*x+27*k^3,by rw [show y=x+9*k by omega];ring⟩

theorem scalar_pair (ax : Scalar b x) (ay : Scalar b y)
    (h : (x*y)^3*f T ≡ F [ZMOD 27]) :
    ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ F [ZMOD 27] := by
  obtain ⟨a,e,ae⟩ := ax
  obtain ⟨c,v,cv⟩ := ay
  refine ⟨a,e,c,v,?_⟩
  have he (t : ℤ) : f (T*(t:Eis))=t^3*f T := by simp [f];ring
  have hd (u w : ℤ) : D b u w= ((u^3-b*w^3:ℤ):Eis) := by simp [D]
  rw [hd,hd,←Int.cast_mul,he]
  exact ((cube27 (ae.mul cv)).mul_right (f T)).trans h

theorem res9 (h : Level b) (hy : Y ≡ b+1 [ZMOD 3]) :
    (b%9=3 → Y^3-b ≡ 7 [ZMOD 9]) ∧ (b%9≠3 → Y^3-b ≡ 1 [ZMOD 9]) := by
  unfold Level at h
  rcases h with hb|hb|hb|hb
  · have e := cube9 (show Y ≡ 1 [ZMOD 3] by unfold Int.ModEq at *;omega)
    unfold Int.ModEq at *
    norm_num at e
    omega
  · have e := cube9 (show Y ≡ 1 [ZMOD 3] by unfold Int.ModEq at *;omega)
    unfold Int.ModEq at *
    norm_num at e
    omega
  · have e := cube9 (show Y ≡ -1 [ZMOD 3] by unfold Int.ModEq at *;omega)
    unfold Int.ModEq at *
    norm_num at e
    omega
  · have e := cube9 (show Y ≡ 0 [ZMOD 3] by unfold Int.ModEq at *;omega)
    unfold Int.ModEq at *
    norm_num at e
    omega

theorem local_three (h : Level b) (hy : Y ≡ b+1 [ZMOD 3])
    (h0 : 9∣b → (Y^3-b)%27=1) (ht : b%9=3 → f T ≡ 2 [ZMOD 9])
    (hu : b%9≠3 → f T=1) :
    ∃ A B C E : Eis, f (T*(D b A B * D b C E)) ≡ Y^3-b [ZMOD 27] := by
  have h1 := Scalar.one b
  rcases (res9 h hy) with ⟨h3,h9⟩
  rcases h with h|h
  · apply scalar_pair h1 h1
    rw [hu (by omega)]
    have := h0 (by omega)
    unfold Int.ModEq
    norm_num
    omega
  have h2 := minus_two h
  by_cases hb : b%9=3
  · have e := h3 hb
    have a := ht hb
    have h' : (-1*1)^3*f T ≡ Y^3-b [ZMOD 27] ∨
        (-(-2)*1)^3*f T ≡ Y^3-b [ZMOD 27] ∨ (-(-2)*(-2))^3*f T ≡ Y^3-b [ZMOD 27] := by
      unfold Int.ModEq at a e ⊢
      have ha : f T%27=2 ∨ f T%27=11 ∨ f T%27=20 := by omega
      norm_num
      rcases ha with ha|ha|ha <;> omega
    exact h'.elim (scalar_pair h1.neg h1) (Or.rec (scalar_pair h2.neg h1) (scalar_pair h2.neg h2))
  have e := h9 hb
  have h' : (1*1)^3*f T ≡ Y^3-b [ZMOD 27] ∨
      (-2*1)^3*f T ≡ Y^3-b [ZMOD 27] ∨ (-2*(-2))^3*f T ≡ Y^3-b [ZMOD 27] := by
    rw [hu hb]
    unfold Int.ModEq at e ⊢
    norm_num
    omega
  exact h'.elim (scalar_pair h1 h1) (Or.rec (scalar_pair h2 h1) (scalar_pair h2 h2))

#print axioms local_three

end ThreeCubesResearch.ResidualTransfer
