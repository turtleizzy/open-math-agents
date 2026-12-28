import Mathlib

/-! A backwards recurrence for the split Hesse trace at 3. -/
namespace ThreeCubesResearch.IDTrace
variable {v f h p d a b c e : ℤ}

structure Stage (v f p d a b : ℤ) : Prop where
  first : p*a=d^3+v*f
  second : d*b=a^2+v*a+v^2
  pos : 0<b
  left : b≤a
  mid : a<d
  big : d^2<p
  pd : IsCoprime p d
  da : IsCoprime d a
  rp : p≡1 [ZMOD v]
  rd : d≡1 [ZMOD v]
  ra : a≡1 [ZMOD 9]
  rb : b≡1 [ZMOD 9]

theorem cop {a v : ℤ} (r : a≡1 [ZMOD v]) : IsCoprime a v := by
  obtain ⟨k,hk⟩ := r.dvd
  exact ⟨1,k,by linear_combination -hk⟩

theorem first_cop (hf : f∣v) (h : p*a=d^3+v*f) (r : d≡1 [ZMOD v]) : IsCoprime p d := by
  have hc := cop r
  obtain ⟨i,j,he⟩ := hc.mul_right (hc.of_isCoprime_of_dvd_right hf)
  exact ⟨j*a,i-j*d^2,by linear_combination j*h+he⟩

theorem second_cop (h : d*b=a^2+v*a+v^2) (r : a≡1 [ZMOD v]) : IsCoprime d a := by
  obtain ⟨i,j,he⟩ := (cop r).pow_right (n:=2)
  exact ⟨j*b,i-j*(a+v),by linear_combination j*h+he⟩

theorem second_residue (h : d*b=a^2+v*a+v^2) (r : a≡1 [ZMOD v]) (s : b≡1 [ZMOD v]) :
    d≡1 [ZMOD v] := by
  have ht : d*b≡a^2 [ZMOD v] := Int.modEq_iff_dvd.mpr ⟨-a-v,by linear_combination -h⟩
  simpa using ((s.mul_left d).symm.trans ht).trans (r.pow 2)

theorem finish (hv : 0<v) (hf : 0<f) (hf' : f∣v) (hb : 0<b) (ha : b≤a)
    (r : a≡1 [ZMOD v]) (s : b≡1 [ZMOD v]) (t : a≡1 [ZMOD 9]) (u : b≡1 [ZMOD 9])
    (h1 : p*a=d^3+v*f) (h2 : d*b=a^2+v*a+v^2) : Stage v f p d a b := by
  have ha0 : 0<a := hb.trans_le ha
  have hda : a<d := by
    by_contra! e
    have h := mul_le_mul e ha hb.le ha0.le
    nlinarith [mul_pos hv ha0,sq_pos_of_pos hv]
  have hd0 := ha0.trans hda
  have hpd : d^2<p := by
    by_contra! e
    have h := mul_le_mul e hda.le ha0.le (sq_nonneg d)
    nlinarith [mul_pos hv hf]
  have rd := second_residue h2 r s
  have h : p*a≡d^3 [ZMOD v] := Int.modEq_iff_dvd.mpr ⟨-f,by linear_combination -h1⟩
  have rp : p≡1 [ZMOD v] := by simpa using ((r.mul_left p).symm.trans h).trans (rd.pow 3)
  exact ⟨h1,h2,hb,ha,hda,hpd,first_cop hf' h1 rd,second_cop h2 r,rp,rd,t,u⟩

theorem initial (hv : 0<v) (hf : 0<f) (hf' : f∣v) :
    ∃ p d, Stage v f p d 1 1 := by
  let d := 1+v+v^2
  exact ⟨d^3+v*f,d,finish hv hf hf' one_pos le_rfl (Int.ModEq.refl _) (Int.ModEq.refl _)
    (Int.ModEq.refl _) (Int.ModEq.refl _) (by ring) (by dsimp [d];ring)⟩

#print axioms initial
#print axioms finish
end ThreeCubesResearch.IDTrace
