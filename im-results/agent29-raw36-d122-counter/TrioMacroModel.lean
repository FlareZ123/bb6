import Std

/-! Macro-boundary certificate for the three D122 recursive transducers.
The DFA and reachable product are untrusted finite data; the two `decide`
checks validate the complete local cover and every edge. No native oracle. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent7TrioMacro

inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

inductive Mode where
  | g | h | k | u | d
  deriving DecidableEq, Repr

structure Rule where
  input : List Digit
  output : List Digit
  next : Mode
  deriving DecidableEq, Repr

def rules : Mode → List Rule
  | .g => [⟨[.one],[.zero,.one],.h⟩,
      ⟨[.zero,.zero],[.one],.u⟩,
      ⟨[.zero,.one],[.one,.one],.k⟩,
      ⟨[.zero,.two],[.one,.two],.k⟩]
  | .h => [⟨[.zero,.zero],[.one],.d⟩,
      ⟨[.zero,.one,.zero],[.one,.one],.d⟩,
      ⟨[.zero,.one,.one],[.one,.two],.d⟩,
      ⟨[.two],[.one,.zero],.d⟩,
      ⟨[.one,.zero],[.zero,.one],.h⟩,
      ⟨[.one,.one],[.zero,.zero,.one],.k⟩,
      ⟨[.one,.two],[.zero,.one,.one],.k⟩]
  | .k => [⟨[.zero,.zero,.zero],[.zero,.one],.h⟩,
      ⟨[.zero,.zero,.one],[.zero,.zero,.one],.k⟩,
      ⟨[.zero,.zero,.two],[.zero,.one,.one],.k⟩,
      ⟨[.zero,.one,.zero],[.zero,.zero,.one],.k⟩,
      ⟨[.zero,.one,.one],[.zero,.one,.one],.k⟩,
      ⟨[.two],[.zero,.one],.h⟩,
      ⟨[.one,.zero],[.one],.u⟩,
      ⟨[.one,.one],[.one,.one],.k⟩,
      ⟨[.one,.two],[.one,.two],.k⟩]
  | .d => [⟨[.zero],[.zero],.d⟩,
      ⟨[.one],[.one],.d⟩,
      ⟨[.two],[.two],.d⟩]
  | .u => [⟨[.zero,.zero],[.two],.d⟩,
      ⟨[.zero,.one,.zero],[.two,.one],.d⟩,
      ⟨[.zero,.one,.one],[.two,.two],.d⟩,
      ⟨[.two],[.two,.zero],.d⟩,
      ⟨[.one,.zero],[.one,.one],.h⟩,
      ⟨[.one,.one],[.one,.zero,.one],.k⟩,
      ⟨[.one,.two],[.one,.one,.one],.k⟩]

def dfa : Array (Option Nat × Option Nat × Option Nat) := #[
  (some 1,some 2,none),
  (some 3,some 4,none),
  (none,some 5,some 3),
  (some 3,none,none),
  (some 6,some 3,none),
  (some 7,some 8,none),
  (some 9,some 10,none),
  (some 11,some 12,none),
  (none,none,some 3),
  (none,some 13,none),
  (some 14,some 15,none),
  (none,some 16,none),
  (none,some 17,none),
  (some 18,none,none),
  (some 19,none,none),
  (none,some 20,none),
  (some 20,none,none),
  (none,some 21,none),
  (none,some 22,none),
  (none,some 23,none),
  (none,some 24,none),
  (none,some 25,none),
  (none,some 3,none),
  (none,some 26,none),
  (none,some 27,none),
  (none,some 28,none),
  (none,some 29,none),
  (some 18,some 30,none),
  (none,some 31,none),
  (none,some 32,none),
  (none,some 33,none),
  (some 9,some 34,none),
  (none,some 35,none),
  (none,some 36,none),
  (none,some 37,none),
  (some 38,some 39,none),
  (none,some 40,some 41),
  (some 42,some 43,none),
  (some 44,none,none),
  (none,some 45,none),
  (none,some 46,none),
  (none,none,some 9),
  (none,some 47,none),
  (none,some 48,none),
  (none,some 49,none),
  (some 50,some 51,none),
  (none,some 52,none),
  (none,some 53,none),
  (none,some 54,none),
  (none,some 9,none),
  (none,some 55,none),
  (none,some 56,none),
  (some 57,some 58,none),
  (some 9,none,none),
  (none,some 59,none),
  (none,some 60,none),
  (none,some 61,none),
  (none,some 62,none),
  (none,some 63,none),
  (none,some 64,none),
  (some 38,none,none),
  (none,some 65,none),
  (some 66,none,none),
  (none,some 67,none),
  (none,some 68,none),
  (none,some 69,none),
  (some 70,none,none),
  (none,some 71,none),
  (none,some 72,some 73),
  (none,some 74,none),
  (none,some 75,none),
  (none,some 76,none),
  (none,some 77,none),
  (none,some 78,none),
  (some 79,some 80,none),
  (none,some 73,none),
  (none,some 81,none),
  (none,some 82,none),
  (some 83,none,none),
  (none,some 84,none),
  (none,some 85,none),
  (none,some 86,none),
  (none,some 87,none),
  (none,some 88,none),
  (some 89,none,none),
  (none,some 90,none),
  (some 91,some 92,none),
  (some 93,some 94,none),
  (none,some 95,none),
  (none,some 96,none),
  (none,some 97,none),
  (none,some 98,none),
  (none,some 99,none),
  (none,some 100,none),
  (none,some 101,none),
  (some 102,none,none),
  (some 103,none,none),
  (some 104,some 105,none),
  (none,some 106,none),
  (none,some 107,none),
  (none,some 108,none),
  (none,some 109,none),
  (none,some 110,none),
  (some 73,none,none),
  (none,some 111,none),
  (none,some 112,none),
  (none,some 83,none),
  (some 113,some 114,none),
  (none,some 115,none),
  (none,some 116,none),
  (none,some 117,none),
  (none,some 118,none),
  (none,some 119,none),
  (none,some 120,none),
  (none,some 121,none),
  (none,some 122,none),
  (some 123,some 124,none),
  (some 125,none,none),
  (none,some 126,none),
  (none,some 127,none),
  (none,some 128,none),
  (none,some 129,none),
  (none,some 130,none),
  (none,some 131,none),
  (none,some 132,none),
  (some 3,some 110,none),
  (none,some 133,none),
  (some 134,some 135,none),
  (none,some 136,none),
  (none,some 137,none),
  (none,some 138,none),
  (none,some 139,none),
  (none,some 140,none),
  (none,some 141,none),
  (none,some 142,none),
  (none,some 143,none),
  (none,some 144,none),
  (some 145,some 146,none),
  (some 147,none,none),
  (none,some 148,none),
  (none,some 149,none),
  (none,some 150,none),
  (none,some 151,none),
  (none,some 152,none),
  (none,some 153,none),
  (none,some 154,none),
  (none,some 155,none),
  (none,some 156,none),
  (none,some 157,none),
  (some 158,some 159,none),
  (some 160,none,none),
  (none,some 161,none),
  (none,some 162,none),
  (some 163,none,none),
  (none,some 164,none),
  (none,some 165,none),
  (some 102,some 166,none),
  (none,some 167,some 168),
  (none,some 169,none),
  (none,some 170,none),
  (some 106,some 171,none),
  (none,some 172,none),
  (some 173,some 80,none),
  (some 106,some 111,none),
  (none,some 174,none),
  (none,some 175,none),
  (none,some 176,none),
  (some 113,none,none),
  (none,none,some 88),
  (none,some 177,none),
  (none,some 178,none),
  (some 102,some 179,none),
  (some 180,some 181,none),
  (none,some 182,none),
  (some 183,some 184,none),
  (some 185,some 186,none),
  (none,some 187,none),
  (none,some 188,none),
  (none,some 189,none),
  (none,some 190,none),
  (none,some 191,none),
  (none,some 192,none),
  (none,some 193,none),
  (none,some 194,none),
  (none,some 195,none),
  (none,some 196,none),
  (none,some 92,none),
  (none,some 197,none),
  (some 57,some 198,none),
  (some 199,some 94,none),
  (none,some 200,none),
  (none,some 201,none),
  (some 123,none,none),
  (none,some 202,none),
  (none,some 203,none),
  (some 134,none,none),
  (none,some 204,none),
  (some 102,some 138,none),
  (none,some 205,none),
  (none,some 206,none),
  (none,some 207,none),
  (some 88,none,none),
  (none,some 208,none),
  (some 209,none,none),
  (none,some 210,none),
  (some 145,none,none),
  (none,some 211,none),
  (some 212,some 150,none),
  (none,some 213,none),
  (some 106,none,none),
  (none,some 214,none),
  (none,some 215,none),
  (none,some 216,none),
  (none,some 217,none),
  (none,some 218,none),
  (none,some 219,none),
  (none,some 220,none),
  (some 158,none,some 73),
  (some 221,none,none),
  (none,some 222,none),
  (some 125,some 210,none),
  (none,some 223,none),
  (some 185,some 138,none),
  (some 89,some 193,none)
]

def dstep (a : Nat) (x : Digit) : Option Nat :=
  (dfa[a]?).bind fun r => match x with
    | .zero => r.1
    | .one => r.2.1
    | .two => r.2.2

def walk (a : Nat) : List Digit → Option Nat
  | [] => some a
  | x::xs => (dstep a x).bind fun b => walk b xs

theorem walk_append (a : Nat) (u v : List Digit) :
    walk a (u++v) = (walk a u).bind (fun b => walk b v) := by
  induction u generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases h : dstep a x <;> simp [walk,h,ih]

structure Triple where
  input : Nat
  output : Nat
  mode : Mode
  deriving DecidableEq, Repr

def cert : List Triple := [
  ⟨0,0,.g⟩,
  ⟨2,4,.h⟩,
  ⟨3,2,.u⟩,
  ⟨4,5,.k⟩,
  ⟨3,3,.d⟩,
  ⟨7,10,.h⟩,
  ⟨8,13,.k⟩,
  ⟨13,16,.k⟩,
  ⟨14,16,.k⟩,
  ⟨15,17,.k⟩,
  ⟨3,8,.u⟩,
  ⟨20,20,.d⟩,
  ⟨17,23,.k⟩,
  ⟨3,22,.h⟩,
  ⟨3,27,.k⟩,
  ⟨26,27,.k⟩,
  ⟨24,25,.k⟩,
  ⟨24,24,.d⟩,
  ⟨25,29,.k⟩,
  ⟨32,33,.k⟩,
  ⟨18,28,.u⟩,
  ⟨30,31,.k⟩,
  ⟨27,27,.d⟩,
  ⟨31,35,.k⟩,
  ⟨38,36,.u⟩,
  ⟨39,40,.k⟩,
  ⟨3,13,.k⟩,
  ⟨36,37,.k⟩,
  ⟨18,18,.d⟩,
  ⟨30,30,.d⟩,
  ⟨18,49,.k⟩,
  ⟨37,45,.k⟩,
  ⟨9,9,.d⟩,
  ⟨50,46,.u⟩,
  ⟨51,52,.k⟩,
  ⟨41,47,.h⟩,
  ⟨46,48,.k⟩,
  ⟨22,22,.d⟩,
  ⟨33,33,.d⟩,
  ⟨53,60,.k⟩,
  ⟨48,56,.k⟩,
  ⟨13,13,.d⟩,
  ⟨60,62,.k⟩,
  ⟨61,63,.k⟩,
  ⟨57,54,.u⟩,
  ⟨58,59,.k⟩,
  ⟨36,36,.d⟩,
  ⟨59,65,.k⟩,
  ⟨49,75,.k⟩,
  ⟨69,71,.k⟩,
  ⟨66,64,.h⟩,
  ⟨67,68,.k⟩,
  ⟨40,40,.d⟩,
  ⟨41,41,.d⟩,
  ⟨68,74,.k⟩,
  ⟨13,78,.k⟩,
  ⟨79,76,.u⟩,
  ⟨80,81,.k⟩,
  ⟨73,73,.d⟩,
  ⟨76,77,.k⟩,
  ⟨46,46,.d⟩,
  ⟨73,84,.h⟩,
  ⟨77,85,.k⟩,
  ⟨3,95,.k⟩,
  ⟨89,86,.h⟩,
  ⟨90,92,.k⟩,
  ⟨78,78,.d⟩,
  ⟨86,87,.k⟩,
  ⟨52,52,.d⟩,
  ⟨83,96,.h⟩,
  ⟨87,97,.k⟩,
  ⟨3,110,.h⟩,
  ⟨103,98,.h⟩,
  ⟨104,99,.u⟩,
  ⟨105,107,.k⟩,
  ⟨83,83,.d⟩,
  ⟨106,108,.k⟩,
  ⟨99,101,.k⟩,
  ⟨57,57,.d⟩,
  ⟨58,58,.d⟩,
  ⟨95,78,.k⟩,
  ⟨108,118,.k⟩,
  ⟨101,112,.k⟩,
  ⟨3,117,.d⟩,
  ⟨118,120,.k⟩,
  ⟨119,121,.k⟩,
  ⟨88,88,.d⟩,
  ⟨88,122,.k⟩,
  ⟨113,109,.u⟩,
  ⟨114,116,.k⟩,
  ⟨62,62,.d⟩,
  ⟨63,63,.d⟩,
  ⟨117,95,.k⟩,
  ⟨122,133,.k⟩,
  ⟨116,127,.k⟩,
  ⟨3,125,.d⟩,
  ⟨133,136,.k⟩,
  ⟨134,129,.u⟩,
  ⟨135,137,.k⟩,
  ⟨95,95,.d⟩,
  ⟨102,130,.u⟩,
  ⟨128,131,.k⟩,
  ⟨129,132,.k⟩,
  ⟨66,66,.d⟩,
  ⟨67,67,.d⟩,
  ⟨117,117,.k⟩,
  ⟨138,150,.k⟩,
  ⟨139,151,.k⟩,
  ⟨132,143,.k⟩,
  ⟨150,153,.k⟩,
  ⟨151,154,.k⟩,
  ⟨152,155,.k⟩,
  ⟨102,102,.d⟩,
  ⟨117,156,.k⟩,
  ⟨144,148,.k⟩,
  ⟨145,140,.u⟩,
  ⟨146,149,.k⟩,
  ⟨70,70,.d⟩,
  ⟨71,71,.d⟩,
  ⟨102,83,.k⟩,
  ⟨166,179,.k⟩,
  ⟨157,172,.k⟩,
  ⟨149,162,.k⟩,
  ⟨83,83,.k⟩,
  ⟨179,118,.k⟩,
  ⟨172,174,.k⟩,
  ⟨173,165,.u⟩,
  ⟨80,175,.k⟩,
  ⟨110,110,.d⟩,
  ⟨163,157,.u⟩,
  ⟨164,169,.k⟩,
  ⟨165,170,.k⟩,
  ⟨75,75,.d⟩,
  ⟨76,76,.d⟩,
  ⟨187,200,.k⟩,
  ⟨168,191,.h⟩,
  ⟨113,181,.u⟩,
  ⟨177,193,.k⟩,
  ⟨170,85,.k⟩,
  ⟨95,95,.k⟩,
  ⟨200,133,.k⟩,
  ⟨201,203,.k⟩,
  ⟨192,195,.k⟩,
  ⟨193,196,.k⟩,
  ⟨117,117,.d⟩,
  ⟨183,177,.u⟩,
  ⟨184,188,.k⟩,
  ⟨185,178,.u⟩,
  ⟨186,189,.k⟩,
  ⟨81,81,.d⟩,
  ⟨102,207,.u⟩,
  ⟨57,202,.u⟩,
  ⟨198,208,.k⟩,
  ⟨189,97,.k⟩,
  ⟨212,141,.u⟩,
  ⟨150,150,.k⟩,
  ⟨208,210,.k⟩,
  ⟨125,125,.d⟩,
  ⟨203,62,.k⟩,
  ⟨134,198,.u⟩,
  ⟨204,206,.k⟩,
  ⟨86,86,.d⟩,
  ⟨117,171,.k⟩,
  ⟨66,213,.h⟩,
  ⟨145,213,.u⟩,
  ⟨211,118,.k⟩,
  ⟨220,171,.k⟩,
  ⟨179,179,.k⟩,
  ⟨217,218,.k⟩,
  ⟨83,75,.k⟩,
  ⟨214,215,.k⟩,
  ⟨91,91,.d⟩,
  ⟨92,92,.d⟩,
  ⟨219,133,.k⟩,
  ⟨214,190,.k⟩,
  ⟨200,200,.k⟩,
  ⟨73,223,.h⟩,
  ⟨221,219,.u⟩,
  ⟨98,98,.d⟩,
  ⟨99,99,.d⟩,
  ⟨185,141,.u⟩,
  ⟨221,200,.u⟩,
  ⟨212,207,.u⟩,
  ⟨89,138,.h⟩,
  ⟨106,106,.d⟩,
  ⟨107,107,.d⟩,
  ⟨204,171,.k⟩,
  ⟨89,150,.h⟩,
  ⟨193,216,.k⟩,
  ⟨103,156,.h⟩,
  ⟨113,113,.d⟩,
  ⟨114,114,.d⟩,
  ⟨103,171,.h⟩,
  ⟨83,176,.d⟩,
  ⟨120,120,.d⟩,
  ⟨121,121,.d⟩,
  ⟨83,190,.d⟩,
  ⟨88,187,.d⟩,
  ⟨128,128,.d⟩,
  ⟨129,129,.d⟩,
  ⟨88,200,.d⟩,
  ⟨95,197,.d⟩,
  ⟨136,136,.d⟩,
  ⟨137,137,.d⟩,
  ⟨95,207,.d⟩,
  ⟨144,144,.d⟩,
  ⟨145,145,.d⟩,
  ⟨146,146,.d⟩,
  ⟨102,212,.d⟩,
  ⟨153,153,.d⟩,
  ⟨154,154,.d⟩,
  ⟨155,155,.d⟩,
  ⟨110,216,.d⟩,
  ⟨163,163,.d⟩,
  ⟨164,164,.d⟩,
  ⟨165,165,.d⟩,
  ⟨117,220,.d⟩,
  ⟨111,111,.d⟩,
  ⟨174,174,.d⟩,
  ⟨175,175,.d⟩,
  ⟨118,118,.d⟩,
  ⟨183,183,.d⟩,
  ⟨184,184,.d⟩,
  ⟨185,185,.d⟩,
  ⟨186,186,.d⟩,
  ⟨126,126,.d⟩,
  ⟨194,194,.d⟩,
  ⟨195,195,.d⟩,
  ⟨196,196,.d⟩,
  ⟨133,133,.d⟩,
  ⟨203,203,.d⟩,
  ⟨134,134,.d⟩,
  ⟨204,204,.d⟩,
  ⟨141,141,.d⟩,
  ⟨209,209,.d⟩,
  ⟨142,142,.d⟩,
  ⟨210,210,.d⟩,
  ⟨150,150,.d⟩,
  ⟨151,151,.d⟩,
  ⟨214,214,.d⟩,
  ⟨160,160,.d⟩,
  ⟨161,161,.d⟩,
  ⟨218,218,.d⟩,
  ⟨171,171,.d⟩,
  ⟨172,172,.d⟩,
  ⟨221,221,.d⟩,
  ⟨179,179,.d⟩,
  ⟨180,180,.d⟩,
  ⟨181,181,.d⟩,
  ⟨223,223,.d⟩,
  ⟨190,190,.d⟩,
  ⟨191,191,.d⟩,
  ⟨192,192,.d⟩,
  ⟨89,89,.d⟩,
  ⟨193,193,.d⟩,
  ⟨200,200,.d⟩,
  ⟨201,201,.d⟩,
  ⟨123,123,.d⟩,
  ⟨96,96,.d⟩,
  ⟨202,202,.d⟩,
  ⟨207,207,.d⟩,
  ⟨131,131,.d⟩,
  ⟨103,103,.d⟩,
  ⟨208,208,.d⟩,
  ⟨212,212,.d⟩,
  ⟨139,139,.d⟩,
  ⟨213,213,.d⟩,
  ⟨216,216,.d⟩,
  ⟨148,148,.d⟩,
  ⟨217,217,.d⟩,
  ⟨220,220,.d⟩,
  ⟨157,157,.d⟩,
  ⟨158,158,.d⟩,
  ⟨167,167,.d⟩,
  ⟨168,168,.d⟩,
  ⟨169,169,.d⟩,
  ⟨177,177,.d⟩,
  ⟨188,188,.d⟩,
  ⟨198,198,.d⟩,
  ⟨205,205,.d⟩
]

def digits : List Digit := [.zero,.one,.two]
def lookaheads : List (List Digit) :=
  digits.flatMap fun x => digits.flatMap fun y => digits.map fun z => [x,y,z]

def pick (w : List Digit) : List Rule → Option Rule
  | [] => none
  | r::rs => if r.input = w.take r.input.length then some r else pick w rs

theorem pick_spec {w : List Digit} {rs : List Rule} {r : Rule}
    (h : pick w rs = some r) : r ∈ rs ∧ r.input = w.take r.input.length := by
  induction rs with
  | nil => simp [pick] at h
  | cons x xs ih =>
    by_cases hx : x.input = w.take x.input.length
    · have e : x = r := by
        rw [pick,if_pos hx] at h
        exact Option.some.inj h
      subst r
      exact ⟨by simp,hx⟩
    · have hh : pick w xs = some r := by
        rw [pick,if_neg hx] at h
        exact h
      obtain ⟨hm,he⟩ := ih hh
      exact ⟨by simp [hm],he⟩

def lookCheck (p : Triple) (w : List Digit) : Bool :=
  match walk p.input w with
  | none => true
  | some _ => (pick w (rules p.mode)).isSome

def ruleCheck (p : Triple) (r : Rule) : Bool :=
  match walk p.input r.input with
  | none => true
  | some a => match walk p.output r.output with
    | none => false
    | some b => decide (⟨a,b,r.next⟩ ∈ cert)

def coverCheck (p : Triple) : Bool := lookaheads.all (lookCheck p)
def edgeCheck (p : Triple) : Bool := (rules p.mode).all (ruleCheck p)

theorem covers_checked : cert.all coverCheck = true := by decide
theorem edges_checked : cert.all edgeCheck = true := by decide

private theorem all_at {α : Type} {xs : List α} {f : α → Bool}
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with e | hm
    · subst x
      exact h.1
    · exact ih h.2 hm

theorem select_rule (p : Triple) (hp : p ∈ cert) (x y z : Digit) (a : Nat)
    (ha : walk p.input [x,y,z] = some a) :
    ∃ r, pick [x,y,z] (rules p.mode) = some r := by
  have hh := all_at (all_at covers_checked hp) (show [x,y,z] ∈ lookaheads by
    cases x <;> cases y <;> cases z <;> decide)
  change lookCheck p [x,y,z] = true at hh
  rw [lookCheck,ha] at hh
  cases h : pick [x,y,z] (rules p.mode) with
  | none => simp [h] at hh
  | some r => exact ⟨r,rfl⟩

theorem edge (p : Triple) (hp : p ∈ cert) (r : Rule) (hr : r ∈ rules p.mode)
    (a : Nat) (ha : walk p.input r.input = some a) :
    ∃ b, walk p.output r.output = some b ∧ ⟨a,b,r.next⟩ ∈ cert := by
  have hh := all_at (all_at edges_checked hp) hr
  change ruleCheck p r = true at hh
  rw [ruleCheck,ha] at hh
  cases h : walk p.output r.output with
  | none => simp [h] at hh
  | some b =>
    refine ⟨b,rfl,?_⟩
    exact of_decide_eq_true (by simpa [h] using hh)

def rank : Mode → Nat
  | .g | .k => 2
  | .h | .u => 1
  | .d => 0

theorem rank_le (q : Mode) : rank q ≤ 2 := by cases q <;> decide

def lenOK (r : Rule) : Bool := decide (0 < r.input.length ∧ r.input.length ≤ 3)

theorem rule_length (q : Mode) (r : Rule) (h : r ∈ rules q) :
    0 < r.input.length ∧ r.input.length ≤ 3 := by
  have hh : (rules q).all lenOK = true := by cases q <;> decide
  exact of_decide_eq_true (all_at hh h)

def zeroDescends (q : Mode) : Bool :=
  match pick [.zero,.zero,.zero] (rules q) with
  | none => false
  | some r => if q = .d then true else decide (rank r.next < rank q)

theorem zero_descends (q : Mode) (hq : q ≠ .d) (r : Rule)
    (hr : pick [.zero,.zero,.zero] (rules q) = some r) : rank r.next < rank q := by
  have h : zeroDescends q = true := by cases q <;> decide
  rw [zeroDescends,hr] at h
  exact of_decide_eq_true (by simpa [hq] using h)

abbrev Stream := Nat → Digit

def push {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | n+1 => s n

def tail {α : Type} (s : Nat → α) : Nat → α := fun n => s (n+1)

@[simp] theorem push_zero {α : Type} (x : α) (s : Nat → α) : push x s 0 = x := rfl
@[simp] theorem tail_push {α : Type} (x : α) (s : Nat → α) : tail (push x s) = s := rfl
@[simp] theorem push_tail {α : Type} (s : Nat → α) : push (s 0) (tail s) = s := by
  funext n
  cases n <;> rfl

def prepend {α : Type} : List α → (Nat → α) → Nat → α
  | [], s => s
  | x::xs, s => push x (prepend xs s)

def front (s : Stream) : Nat → List Digit
  | 0 => []
  | n+1 => s 0 :: front (tail s) n

def drop : Nat → Stream → Stream
  | 0, s => s
  | n+1, s => drop n (tail s)

theorem drop_apply (k n : Nat) (s : Stream) : drop k s n = s (k+n) := by
  induction k generalizing s with
  | zero => simp [drop]
  | succ k ih =>
    simp only [drop,ih,tail]
    congr 1
    omega

theorem prefix_add (s : Stream) (k n : Nat) :
    front s (k+n) = front s k ++ front (drop k s) n := by
  induction k generalizing s with
  | zero => simp [front,drop]
  | succ k ih => simp [Nat.succ_add,front,drop,ih]

theorem prefix_take (s : Stream) (k n : Nat) (h : k ≤ n) :
    (front s n).take k = front s k := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [front,ih (tail s) n (by omega : k ≤ n)]

theorem prefix_drop (s : Stream) (k : Nat) : prepend (front s k) (drop k s) = s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [front,drop,prepend,ih]

theorem prefix_three (s : Stream) : front s 3 = [s 0,s 1,s 2] := rfl

def Accepted (a : Nat) (s : Stream) : Prop :=
  ∀ n, ∃ b, walk a (front s n) = some b

theorem accepted_drop {a b : Nat} {s : Stream} {k : Nat}
    (h : walk a (front s k) = some b) (hs : Accepted a s) :
    Accepted b (drop k s) := by
  intro n
  obtain ⟨c,hc⟩ := hs (k+n)
  rw [prefix_add,walk_append,h] at hc
  exact ⟨c,hc⟩

theorem accepted_push {a b : Nat} {x : Digit} {s : Stream}
    (h : dstep a x = some b) (hs : Accepted b s) : Accepted a (push x s) := by
  intro n
  cases n with
  | zero => exact ⟨a,rfl⟩
  | succ n =>
    obtain ⟨c,hc⟩ := hs n
    exact ⟨c,by simpa [front,walk,h] using hc⟩

theorem accepted_prepend {a b : Nat} (u : List Digit) (s : Stream)
    (h : walk a u = some b) (hs : Accepted b s) : Accepted a (prepend u s) := by
  induction u generalizing a with
  | nil =>
    have e : a = b := by simpa [walk] using h
    subst a
    exact hs
  | cons x xs ih =>
    cases hd : dstep a x with
    | none => simp [walk,hd] at h
    | some c =>
      have hh : walk c xs = some b := by simpa [walk,hd] using h
      exact accepted_push hd (ih hh)

def Cutoff (s : Stream) (k : Nat) : Prop := ∀ j, k ≤ j → s j = .zero

theorem cutoff_drop {s : Stream} {k : Nat} (h : Cutoff s k) (m : Nat) :
    Cutoff (drop m s) (k-m) := by
  intro j hj
  rw [drop_apply]
  exact h _ (by omega)

theorem cutoff_prepend (u : List Digit) {s : Stream} {k : Nat} (h : Cutoff s k) :
    Cutoff (prepend u s) (u.length+k) := by
  induction u with
  | nil => simpa [prepend] using h
  | cons x xs ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      change prepend xs s j = .zero
      exact ih j (by simp at hj; omega)

/-- Finite active macro evaluation; copy terminates without inspecting its suffix. -/
inductive Eval : Mode → Stream → Stream → Prop where
  | copy (s : Stream) : Eval .d s s
  | step (q : Mode) (r : Rule) (hr : r ∈ rules q) (s t : Stream)
      (h : Eval r.next s t) : Eval q (prepend r.input s) (prepend r.output t)

theorem copy_accept (p : Triple) (hp : p ∈ cert) (hq : p.mode = .d)
    (s : Stream) (hs : Accepted p.input s) : Accepted p.output s := by
  intro n
  induction n generalizing p s with
  | zero => exact ⟨p.output,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hs 1
    let r : Rule := ⟨[s 0],[s 0],.d⟩
    have hr : r ∈ rules p.mode := by
      rw [hq]
      cases h : s 0 <;> simp [r,rules,h]
    obtain ⟨b,hb,hp'⟩ := edge p hp r hr a ha
    have hs' : Accepted a (tail s) := accepted_drop (k := 1) ha hs
    obtain ⟨c,hc⟩ := ih ⟨a,b,.d⟩ hp' rfl (tail s) hs'
    refine ⟨c,?_⟩
    change walk p.output ([s 0] ++ front (tail s) n) = some c
    rw [walk_append,hb]
    exact hc

/-- An accepted finitely supported input has a finite evaluation with accepted,
finitely supported output. The measure decreases even on the implicit zero tail. -/
theorem total_bounded (fuel : Nat) (p : Triple) (s : Stream) (k : Nat)
    (hp : p ∈ cert) (hs : Accepted p.input s) (hk : Cutoff s k)
    (hf : 3*k + rank p.mode ≤ fuel) :
    ∃ t j, Eval p.mode s t ∧ Accepted p.output t ∧ Cutoff t j := by
  induction fuel using Nat.strongRecOn generalizing p s k with
  | ind fuel ih =>
    by_cases hd : p.mode = .d
    · exact ⟨s,k,(by rw [hd]; exact Eval.copy s),copy_accept p hp hd s hs,hk⟩
    · obtain ⟨a,ha⟩ := hs 3
      rw [prefix_three] at ha
      obtain ⟨r,hr⟩ := select_rule p hp (s 0) (s 1) (s 2) a ha
      obtain ⟨hm,he⟩ := pick_spec hr
      obtain ⟨hlen,hmax⟩ := rule_length p.mode r hm
      let m := r.input.length
      have hin : r.input = front s m := by
        rw [← prefix_three] at he
        exact he.trans (prefix_take s m 3 hmax)
      obtain ⟨a',ha'⟩ := hs m
      have ha'' : walk p.input r.input = some a' := by rw [hin]; exact ha'
      obtain ⟨b',hb',hp'⟩ := edge p hp r hm a' ha''
      have dec : 3*(k-m)+rank r.next < fuel := by
        by_cases hz : k = 0
        · subst k
          have h0 := hk 0 (by omega)
          have h1 := hk 1 (by omega)
          have h2 := hk 2 (by omega)
          rw [h0,h1,h2] at hr
          have hlt := zero_descends p.mode hd r hr
          omega
        · have hle := rank_le r.next
          have hm' : 0 < m := hlen
          omega
      obtain ⟨t,j,ht,haT,hcut⟩ :=
        ih (3*(k-m)+rank r.next) dec ⟨a',b',r.next⟩ (drop m s) (k-m)
          hp' (accepted_drop ha' hs) (cutoff_drop hk m) (Nat.le_refl _)
      have hsrc : prepend r.input (drop m s) = s := by rw [hin,prefix_drop]
      refine ⟨prepend r.output t,r.output.length+j,?_,accepted_prepend r.output t hb' haT,cutoff_prepend r.output hcut⟩
      rw [← hsrc]
      exact Eval.step p.mode r hm (drop m s) t ht

def zeroStream : Stream := fun _ => .zero

theorem zero_prefix (n : Nat) : front zeroStream n = List.replicate n Digit.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Digit.zero :: front zeroStream n = _
    rw [ih]
    rfl

theorem zero_walk (n : Nat) : ∃ a, walk 3 (List.replicate n Digit.zero) = some a := by
  induction n with
  | zero => exact ⟨3,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a,by
      rw [List.replicate_succ,walk,show dstep 3 .zero = some 3 from rfl]
      exact ha⟩

theorem seed_accepted : Accepted 0 zeroStream := by
  intro n
  rw [zero_prefix]
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨1,rfl⟩
    | succ n =>
      obtain ⟨a,ha⟩ := zero_walk n
      exact ⟨a,by
        rw [List.replicate_succ,walk,show dstep 0 .zero = some 1 from rfl]
        change walk 1 (List.replicate (n+1) Digit.zero) = some a
        rw [List.replicate_succ,walk,show dstep 1 .zero = some 3 from rfl]
        exact ha⟩

theorem g_total (s : Stream) (k : Nat) (hs : Accepted 0 s) (hk : Cutoff s k) :
    ∃ t j, Eval .g s t ∧ Accepted 0 t ∧ Cutoff t j :=
  total_bounded (3*k+2) ⟨0,0,.g⟩ s k (by decide) hs hk (Nat.le_refl _)

#print axioms covers_checked
#print axioms edges_checked
#print axioms g_total
end BB6.Agent7TrioMacro
