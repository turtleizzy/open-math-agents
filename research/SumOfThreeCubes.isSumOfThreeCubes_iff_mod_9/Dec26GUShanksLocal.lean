import Dec26GUShanksTwentySeven
import Dec26GUShanksChoose
import Mathlib.RingTheory.Coprime.Lemmas

/-! Two local square conditions on the remaining integer. -/
namespace ThreeCubesResearch.GUShanks
open GURec

def J (g r R L : ℤ) := 4*R*L-3*(3*r^2+2*r*(g-r)+3*(g-r)^2)

variable {n d w R L x i : ℤ} {j : ℕ} {p : State ℤ}

theorem Row.identity (o : Row n d w j p R L) :
    p.x*J p.x (d*R) R L=4*(n-(p.x-d*R)^3)-p.x^3 := by
  unfold J
  linear_combination 4*o.level

theorem cancel {g m a b : ℤ} (hg : g ≡ 1 [ZMOD m]) {k : ℕ}
    (h : g*a ≡ g*b [ZMOD m^k]) : a ≡ b [ZMOD m^k] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hg
  have cp : IsCoprime m g := ⟨u,1,by linear_combination -hu⟩
  rw [Int.modEq_iff_dvd] at h ⊢
  apply (show IsCoprime (m^k) g from cp.pow_left).dvd_of_dvd_mul_left
  rwa [mul_sub]

theorem cube₈ {a : ℤ} (e : a%2=1) : a^3 ≡ a [ZMOD 8] := by
  obtain ⟨u,hu⟩ := (show (2:ℤ)∣a-1 by omega)
  have ev : (2:ℤ)∣u*(u+1) := by
    rcases (show 2∣u ∨ 2∣u+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  obtain ⟨v,hv⟩ := ev
  rw [show a=2*u+1 by omega,Int.modEq_iff_dvd]
  exact ⟨-u^2-u^3-v,by linear_combination -4*hv⟩

theorem cube₉ {a b : ℤ} (e : a ≡ b [ZMOD 3]) : a^3 ≡ b^3 [ZMOD 9] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp e
  rw [show b=a+3*u by omega,Int.modEq_iff_dvd]
  exact ⟨u*(a^2+3*a*u+3*u^2),by ring⟩

theorem cube₈₁ {a b : ℤ} (e : a ≡ b [ZMOD 27]) : a^3 ≡ b^3 [ZMOD 81] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp e
  rw [show b=a+27*u by omega,Int.modEq_iff_dvd]
  exact ⟨u*(a^2+27*a*u+243*u^2),by ring⟩

theorem Row.dyadic (o : Row n d w j p R L) (h : Choice n d w) :
    J p.x (d*R) R L ≡ 3 [ZMOD 8] := by
  have t : p.x%2=1 ∧ (n-(p.x-d*R)^3)%2=1 := by
    rcases h.2.1 with ⟨en,ed,rfl⟩|⟨en,ed,rfl⟩
    · have a : (n:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr (by norm_num; omega)
      have x := (o.bad (m:=2) (by rw [a,zero_mul]) (by simp)).1
      have h0 : (p.x:ZMod 2)-d*R=1 := by
        rw [x,show (d:ZMod 2)=0 from (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mpr
          (by norm_num; omega),zero_mul,sub_zero]
      have y : (↑(n-(p.x-d*R)^3:ℤ):ZMod 2)=1 := by
        push_cast
        rw [a,h0]
        decide
      exact ⟨(ZMod.intCast_eq_intCast_iff _ 1 2).mp (by simpa using x),
        (ZMod.intCast_eq_intCast_iff _ 1 2).mp (by simpa using y)⟩
    have a : (n:ZMod 2)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff n 1 2).mpr en
    have b : (d:ZMod 2)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff d 1 2).mpr
        (show d ≡ 1 [ZMOD (↑(2:ℕ):ℤ)] by unfold Int.ModEq; norm_num; omega)
    obtain ⟨x,y⟩ := o.good₂ a b
    have z : (↑(n-(p.x-d*R)^3:ℤ):ZMod 2)=1 := by
      push_cast
      rw [a,x,y,b]
      decide
    exact ⟨(ZMod.intCast_eq_intCast_iff _ 1 2).mp (by simpa using x),
      (ZMod.intCast_eq_intCast_iff _ 1 2).mp (by simpa using z)⟩
  apply cancel (m:=2) (k:=3) (show p.x ≡ 1 [ZMOD 2] from t.1)
  rw [o.identity]
  have hc := cube₈ t.1
  unfold Int.ModEq at hc ⊢
  norm_num
  omega

theorem Row.hard (o : Row n d w j p R L) (hn : n%9=6) (hw : w=1 ∧ x=1 ∨ w=4 ∧ x=7)
    (hi : x*i ≡ 1 [ZMOD 27]) (ht : 81∣test n d x i) (pg : p.x ≡ 1 [ZMOD 3]) :
    J p.x (d*R) R L ≡ 27 [ZMOD 81] := by
  obtain ⟨hx,hy⟩ := o.last (by omega) hw
  have eq := o.tall.valid.exchange
  rw [o.first,o.second] at eq
  have eg : p.x ≡ g0 n d x [ZMOD 27] := calc
    _ ≡ p.x*p.next.y [ZMOD 27] := by simpa using hy.symm.mul_left p.x
    _ = p.y^3+n*(n*d^3) := eq
    _ ≡ x^3+n*(n*d^3) [ZMOD 27] := (hx.pow 3).add_right _
    _ = _ := by unfold g0;ring
  have er : R ≡ R0 n d x i [ZMOD 27] := calc
    _ ≡ R*(x*i) [ZMOD 27] := by simpa using hi.symm.mul_left R
    _ = R*x*i := by ring
    _ ≡ R*p.y*i [ZMOD 27] := (hx.symm.mul_left R).mul_right i
    _ = (p.x^3+n)*i := by rw [o.exchange]
    _ ≡ _ [ZMOD 27] := ((eg.pow 3).add_right n).mul_right i
  have ez := cube₈₁ (eg.sub (er.mul_left d))
  have ec := cube₈₁ eg
  apply cancel (m:=3) (k:=4) pg
  rw [o.identity]
  unfold test at ht
  unfold Int.ModEq at ec ez eg ⊢
  norm_num
  omega


theorem Row.ternary (o : Row n d w j p R L) (h : Choice n d w) :
    J p.x (d*R) R L ≡ 3 [ZMOD 9] ∨ J p.x (d*R) R L ≡ 27 [ZMOD 81] := by
  have hw : (w:ZMod 3)=1 := by
    rcases h.2.1 with ⟨_,_,e⟩|⟨_,_,e⟩ <;> rw [e] <;> decide
  have pair : (p.x:ZMod 3)=1 ∧ ((d:ZMod 3)=0 ∨ (R:ZMod 3)=1) := by
    by_cases en : n%3=0
    · have an : (n:ZMod 3)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mpr (by norm_num; omega)
      obtain ⟨a,b⟩ := o.bad (m:=3) (by rw [an,zero_mul]) hw
      have x := congrArg (fun t : ℤ => (t:ZMod 3)) o.exchange
      exact ⟨a,.inr (by simpa [a,b,an] using x)⟩
    by_cases ed : d%3=0
    · have ad : (d:ZMod 3)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mpr (by norm_num; omega)
      exact ⟨(o.bad (m:=3) (by simp [ad]) hw).1,.inl ad⟩
    have hz := h.2.2
    have an : (n:ZMod 3)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff n 1 3).mpr
        (show n ≡ 1 [ZMOD (↑(3:ℕ):ℤ)] by unfold Int.ModEq; norm_num; omega)
    have ad : (d:ZMod 3)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff d 1 3).mpr
        (show d ≡ 1 [ZMOD (↑(3:ℕ):ℤ)] by unfold Int.ModEq; norm_num; omega)
    obtain ⟨a,b⟩ := o.good₃ an ad hw
    exact ⟨a,.inr b⟩
  have pg : p.x ≡ 1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ 1 3).mp (by simpa using pair.1)
  have dr : d*R ≡ d [ZMOD 3] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
    push_cast
    rcases pair.2 with a|a <;> simp [a]
  have pz := pg.sub dr
  have q := h.2.2
  rcases q with ⟨hn,_,⟨w1,t⟩|⟨w4,t⟩⟩|q
  · exact .inr (o.hard hn (.inl ⟨w1,rfl⟩) (by decide) t pg)
  · exact .inr (o.hard hn (.inr ⟨w4,rfl⟩) (by decide) t pg)
  left
  apply cancel (m:=3) (k:=2) pg
  rw [o.identity]
  have cg := cube₉ pg
  unfold Int.ModEq at pg pz cg ⊢
  rcases q with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have cz := cube₉ (show p.x-d*R ≡ -1 [ZMOD 3] by unfold Int.ModEq; omega)
    unfold Int.ModEq at cz
    norm_num at cg cz ⊢
    omega
  · have cz := cube₉ (show p.x-d*R ≡ 0 [ZMOD 3] by unfold Int.ModEq; omega)
    unfold Int.ModEq at cz
    norm_num at cg cz ⊢
    omega
  have cz := cube₉ (show p.x-d*R ≡ 1 [ZMOD 3] by unfold Int.ModEq; omega)
  unfold Int.ModEq at cz
  norm_num at cg cz ⊢
  omega

#print axioms Row.identity
#print axioms Row.dyadic
#print axioms Row.ternary
end ThreeCubesResearch.GUShanks
