import Dec27TriLift

/-! Simultaneous short factor for two integral elements of a pure cubic
order. The determinant of their two coefficient pairs is the divisor. -/
namespace ThreeCubesResearch.ID.Frame
open NormGrid ThreeFactors

def rev (X : Vec ℤ) : Vec ℤ := ⟨X.t,X.s,X.r⟩
def cross (X Y : Vec ℤ) : Vec ℤ :=
  ⟨X.s*Y.t-X.t*Y.s,X.t*Y.r-X.r*Y.t,X.r*Y.s-X.s*Y.r⟩
def lin (a b : ℤ) (X Y : Vec ℤ) : Vec ℤ :=
  ⟨a*X.r-b*Y.r,a*X.s-b*Y.s,a*X.t-b*Y.t⟩

variable {n q s t z d w h : ℤ} {A B V : Vec ℤ}

theorem volume (n q s t z : ℤ) (R : Vec ℤ) :
    cross (mul n (base q s) R) (mul n (base t z) R) =
    sc (s*t-z*q) (rev (adj n R)) := by
  apply Vec.ext <;> simp only [cross,base,mul,rev,adj,sc] <;> ring

theorem divided (hw : d ∣ n-w^3) (hq : d ∣ q-s*w) (he : d ∣ ev w A) :
    ∃ B, mul n (base q s) (adj n A)=sc d B := by
  obtain ⟨T,hT⟩ := divides_adjoint hw he
  obtain ⟨k,hk⟩ := hq
  refine ⟨lin k s (adj n A) T,?_⟩
  have e : mul n (base q s) (adj n A) =
      lin (q-s*w) s (adj n A) (mul n (thetaSub w) (adj n A)) := by
    apply Vec.ext <;> simp only [base,mul,lin,thetaSub] <;> ring
  rw [e,hT,hk]
  apply Vec.ext <;> simp only [lin,sc] <;> ring

theorem multiply (hd : d≠0) (hn : N n A=h*d)
    (hb : mul n (base q s) (adj n A)=sc d B) :
    mul n A B=sc h (base q s) := by
  apply sc_inj hd
  rw [NormGrid.mul_comm n A B,←mul_sc,←hb,adj_cancel,hn]
  apply Vec.ext <;> simp only [sc] <;> ring

theorem root (hg : IsCoprime s d) (hq : d ∣ q^3-n*s^3) (he : s*t-z*q=d) :
    ∃ w, d ∣ n-w^3 ∧ d ∣ q-s*w ∧ d ∣ t-z*w := by
  have h1 := hg.symm.pow_right (n:=3)
  have h2 := hg.symm
  obtain ⟨a,b,h⟩ := hg
  have hb : d ∣ q-s*(a*q) := ⟨b*q,by linear_combination -q*h⟩
  refine ⟨a*q,?_,hb,?_⟩
  · have c := ((Int.modEq_iff_dvd.mpr hb).pow 3).dvd
    apply h1.dvd_of_dvd_mul_left
    rw [show s^3*(n-(a*q)^3)=(q^3-(s*(a*q))^3)-(q^3-n*s^3) by ring]
    exact dvd_sub c hq
  · apply h2.dvd_of_dvd_mul_left
    rw [show s*(t-z*(a*q))=d+z*(q-s*(a*q)) by linear_combination he]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hb _)

structure Data (n q s t z d h : ℤ) (A B V : Vec ℤ) : Prop where
  allowed : Allowed n h
  small : Small n d A
  norm : N n A=h*d
  left : mul n (base q s) (adj n A)=sc d B
  right : mul n (base t z) (adj n A)=sc d V

theorem exists_data (hn : ReciprocalPlane.Noncube n) (hd : d≠0) (hg : IsCoprime s d)
    (hq : d ∣ q^3-n*s^3) (he : s*t-z*q=d) :
    ∃ h A B V, Data n q s t z d h A B V := by
  obtain ⟨w,hw,hq',ht⟩ := root hg hq he
  obtain ⟨h,A,h1,h2,h3,h4⟩ := short hn hd hw
  obtain ⟨B,hb⟩ := divided hw hq' h3
  obtain ⟨V,hv⟩ := divided hw ht h3
  exact ⟨h,A,B,V,h1,h2,h4,hb,hv⟩

theorem Data.products (H : Data n q s t z d h A B V) (hd : d≠0) :
    mul n A B=sc h (base q s) ∧ mul n A V=sc h (base t z) :=
  ⟨multiply hd H.norm H.left,multiply hd H.norm H.right⟩

theorem Data.geometry (H : Data n q s t z d h A B V) (hd : d≠0)
    (he : s*t-z*q=d) :
    cross B V = sc h (rev A) ∧ lin s z V B=adj n A ∧
    lin q t V B=mul n (thetaSub 0) (adj n A) := by
  have v := volume n q s t z (adj n A)
  rw [H.left,H.right,adj_twice,he,H.norm] at v
  have e : ∀ R : Vec ℤ,
      lin s z (mul n (base t z) R) (mul n (base q s) R)=sc (s*t-z*q) R ∧
      lin q t (mul n (base t z) R) (mul n (base q s) R)=
        sc (s*t-z*q) (mul n (thetaSub 0) R) := by
    intro R
    constructor <;> apply Vec.ext <;> simp only [lin,mul,base,sc,thetaSub] <;> ring
  obtain ⟨e1,e2⟩ := e (adj n A)
  rw [H.left,H.right,he] at e1 e2
  refine ⟨sc_inj (pow_ne_zero 2 hd) ?_,sc_inj hd ?_,sc_inj hd ?_⟩
  · convert v using 1 <;> apply Vec.ext <;> simp only [sc,cross,rev] <;> ring
  · convert e1 using 1
    apply Vec.ext <;> simp only [lin,sc] <;> ring
  · convert e2 using 1
    apply Vec.ext <;> simp only [lin,sc] <;> ring

#print axioms exists_data
#print axioms Data.products
#print axioms Data.geometry

end ThreeCubesResearch.ID.Frame
