import Dec30VTCut
import Dec30NXHRow
import Dec30NXFourteen
import Dec30CBTurnSeeds

/-! Signed density zero for the five indicated families and paths from them. -/
namespace ThreeCubesResearch.VT.Ban

open Filter Topology Bridge.Reflect Bridge.Turn NX.Toric

set_option maxHeartbeats 2200000

inductive Origin (n : ℤ) : ℤ → ℤ → ℤ → Prop
  | one {w : ℤ} (h : w%9=4) (i : n=3*w ∨ n= -(3*w)) :
      Origin n (first h).a (first h).b (first h).c
  | two {w : ℤ} (h : w%9=4) (i : n=3*w ∨ n= -(3*w)) :
      Origin n (second h).a (second h).b (second h).c
  | low {w : ℤ} (i : n=3*w ∨ n= -(3*w)) :
      Origin n (Degree14.A w) (Degree14.B w) (Degree14.C w)
  | mid {w f g : ℤ} (i : n=3*w ∨ n= -(3*w)) :
      Origin n (Degree42.A w f) (Degree42.B g) (Degree42.C w f g)
  | upper {w l p f g : ℤ} (h : High.Frame w l p f g) (i : n=w ∨ n= -w) :
      Origin n (High.X w l p f) (High.Y l g) (Degree42.C (l*p*w) f g)

variable {n a b c w l p f g : ℤ}

theorem frame (h : High.Frame w l p f g) : l*p=9 ∨ l*p=243 := by
  have i := h.lp
  have j := h.pp
  have d := h.degree
  have k : l≤3 := by
    by_contra! u
    have v : (4:ℤ)^4*3≤l^4*p :=
      mul_le_mul (pow_le_pow_left₀ (by decide) (by omega) _) j (by decide) (by positivity)
    omega
  interval_cases l <;> norm_num at d ⊢ <;> omega

theorem Origin.cut (i : Origin n a b c) (r : Reach n a b c) : Cut n := by
  cases i with
  | @one w h i =>
    apply line i _ r
    exact .inr (.inr ⟨⟨-(v w)^2,by change -(w+1)*(v w)^2=_;ring⟩,⟨w+1,by change (w+1)^2=_;ring⟩⟩)
  | @two w h i =>
    apply line i _ r
    exact .inl ⟨⟨64*w^3*(w+1),by change 64*w^3*(w+1)^2=_;ring⟩,
      ⟨-(Bridge.Turn.q w)^2,by change -(w+1)*(Bridge.Turn.q w)^2=_;ring⟩⟩
  | @low w i =>
    apply line i _ r
    exact .inr (.inr ⟨⟨(w*(2-w))^3*Degree14.g w,by unfold Degree14.C Degree14.J;ring⟩,
      ⟨(w+1)*(Degree14.f w)^2,by unfold Degree14.A Degree14.H;ring⟩⟩)
  | @mid w f g i =>
    apply quadratic i _ r
    exact .inr (.inr ⟨⟨-Degree42.V w*f*g,by unfold Degree42.C Degree42.V;ring⟩,
      ⟨w^3*f^2,by unfold Degree42.A Degree42.V;ring⟩⟩)
  | @upper w l p f g h i =>
    have j : Pair ((l*p*w)^2-l*p*w+1)
        (High.X w l p f) (High.Y l g) (Degree42.C (l*p*w) f g) :=
      .inr (.inr ⟨⟨-Degree42.V (l*p*w)*f*g,by unfold Degree42.C Degree42.V;ring⟩,
        ⟨(p*w)^3*f^2,by unfold High.X Degree42.V;ring⟩⟩)
    rcases frame h with e|e
    · apply nine i _ r
      rwa [←e]
    apply high i _ r
    rwa [←e]

def Hit (n : ℤ) := ∃ a b c, Origin n a b c ∧ (Reach n a b c ∨ Reach (-n) a b c)

theorem origin_zero : Tendsto (freq (fun n : ℕ => Hit n)) atTop (𝓝 0) := by
  apply join_zero cut_zero cut_zero
  rintro n ⟨a,b,c,h,i|i⟩
  · exact .inl (h.cut i)
  exact .inl (h.cut (by simpa using i.neg))

#print axioms frame
#print axioms Origin.cut
#print axioms origin_zero

end ThreeCubesResearch.VT.Ban
