import Chart29Content
/-! Uniform coefficient content of the sextic obtained by taking chords from a fixed
endpoint to the P29 cubic. The identities combine its seven coefficients explicitly. -/
namespace ThreeCubesResearch.SecantCoefficientContent
open Chart29Content (X Y Z D)
def h0 (a b c d : ℤ) :=
  (724674233284)*(d*a)+(555397562500)*(d*b)+(647979920784)*(d*c)+(-203285186400)*a^2+(-177965700000)*b^2+(-192227313600)*c^2
def h1 (a b c d : ℤ) :=
  (-4350476649672)*(d*a)+(-733746321000)*(d*b)+(-2092505394672)*(d*c)+(998764111256)*a^2+(457727794600)*b^2+(677808513744)*c^2
def h2 (a b c d : ℤ) :=
  (9841604863956)*(d*a)+(-704793676476)*(d*b)+(4985273502756)*(d*c)+(-2129881151940)*a^2+(-509765541564)*b^2+(-1553962630560)*c^2
def h3 (a b c d : ℤ) :=
  (-11327997978028)*(d*a)+(1594713138172)*(d*b)+(-5991576363696)*(d*c)+(2702155791418)*a^2+(-49886598442)*b^2+(1911079418832)*c^2
def h4 (a b c d : ℤ) :=
  (7944264520524)*(d*a)+(-236336861484)*(d*b)+(5272715567496)*(d*c)+(-1878269234554)*a^2+(598614534290)*b^2+(-1576255217890)*c^2
def h5 (a b c d : ℤ) :=
  (-3166826220120)*(d*a)+(-826294639632)*(d*b)+(-1703482304832)*(d*c)+(756074079510)*a^2+(-472216311774)*b^2+(537477913524)*c^2
def h6 (a b c d : ℤ) :=
  (662441349025)*(d*a)+(422717127889)*(d*b)+(173090945764)*(d*c)+(-116734324625)*a^2+(93250201975)*b^2+(-59670823850)*c^2
def K : ℤ := 568853067886937231417927313435942528

theorem coefficients (a b c d t : ℤ) :
    d*(a*(X t 1)^2+b*(Y t 1)^2+c*(Z t 1)^2) -
    (D t 1)*(a^2*X t 1+b^2*Y t 1+c^2*Z t 1) =
    (h0 a b c d)*t^0+(h1 a b c d)*t^1+(h2 a b c d)*t^2+(h3 a b c d)*t^3+(h4 a b c d)*t^4+(h5 a b c d)*t^5+(h6 a b c d)*t^6 := by
  unfold X Y Z D Chart29Content.F h0 h1 h2 h3 h4 h5 h6
  ring

def combine (x0 x1 x2 x3 x4 x5 x6 : ℤ) (a b c d : ℤ) : ℤ :=
  x0*(h0 a b c d)+x1*(h1 a b c d)+x2*(h2 a b c d)+x3*(h3 a b c d)+x4*(h4 a b c d)+x5*(h5 a b c d)+x6*(h6 a b c d)
private theorem ida (a b c d : ℤ) : K*a^2 =
    combine (-132419508677410832011106448) (-176829310477171245723515616) (-171535521329235784037891336) (-58801683272800314146614314) (139485900189747652990405236) (363495970482821444705997518) (591394807055799554509239048) a b c d := by
  unfold K combine h0 h1 h2 h3 h4 h5 h6
  ring
private theorem idb (a b c d : ℤ) : K*b^2 =
    combine (-46764052573301938798811142) (-46194290670109072876799607) (-32760359439811832981301104) (-5506669484105572170760449) (28997411129687154380723394) (60530625499461656866351879) (81944402578063705943414532) a b c d := by
  unfold K combine h0 h1 h2 h3 h4 h5 h6
  ring
private theorem idc (a b c d : ℤ) : K*c^2 =
    combine (-282895681307069874424033032) (-94850415842639060983501428) (132677083460916558177629920) (151583685661830667637930076) (-55512186347247171071510520) (-406227241465680250762003428) (-968690498743146077491763952) a b c d := by
  unfold K combine h0 h1 h2 h3 h4 h5 h6
  ring
/-- A Bézout identity for the three squared coordinates bounds all common
divisors of the coefficients by the same constant for all endpoints. -/
theorem content_dvd {a b c d k i j l : ℤ} (cop : i*a^2+j*b^2+l*c^2=1)
    (e0 : k∣h0 a b c d) (e1 : k∣h1 a b c d) (e2 : k∣h2 a b c d) (e3 : k∣h3 a b c d) (e4 : k∣h4 a b c d) (e5 : k∣h5 a b c d) (e6 : k∣h6 a b c d) : k∣K := by
  have common (x0 x1 x2 x3 x4 x5 x6 : ℤ) : k∣combine x0 x1 x2 x3 x4 x5 x6 a b c d :=
    dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right e0 _) (dvd_mul_of_dvd_right e1 _)) (dvd_mul_of_dvd_right e2 _)) (dvd_mul_of_dvd_right e3 _)) (dvd_mul_of_dvd_right e4 _)) (dvd_mul_of_dvd_right e5 _)) (dvd_mul_of_dvd_right e6 _)
  have ha : k∣K*a^2 := (ida a b c d) ▸ common _ _ _ _ _ _ _
  obtain ⟨u,eu⟩ := ha
  have hb : k∣K*b^2 := (idb a b c d) ▸ common _ _ _ _ _ _ _
  obtain ⟨v,ev⟩ := hb
  have hc : k∣K*c^2 := (idc a b c d) ▸ common _ _ _ _ _ _ _
  obtain ⟨w,ew⟩ := hc
  exact ⟨i*u+j*v+l*w,by linear_combination i*eu+j*ev+l*ew-K*cop⟩

#print axioms coefficients
#print axioms content_dvd
end ThreeCubesResearch.SecantCoefficientContent
