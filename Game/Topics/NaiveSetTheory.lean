import Game.Topics.CantorTheorem

open Set

namespace TextII
set_option autoImplicit false

def restrictSet {α : Type*} (A : Set α) (P : α → Prop) : Set α :=
  {x | x ∈ A ∧ P x}
def smallInts : Set ℤ := {x | -3 ≤ x ∧ x ≤ 3}
def nonnegativeSmallInts : Set ℤ :=
  TextII.restrictSet TextII.smallInts (fun x => 0 ≤ x)
def allNonnegativeInts : Set ℤ := {x | 0 ≤ x}
def RussellSpec {U : Type*} (E : U → U → Prop) (R : U) : Prop :=
  ∀ x : U, E x R ↔ ¬ E x x
def Unrestricted {U : Type*} (E : U → U → Prop) : Prop :=
  ∀ P : U → Prop, ∃ R : U, ∀ x : U, E x R ↔ P x
def BoundedRussellSpec {U : Type*} (E : U → U → Prop) (A R : U) : Prop :=
  ∀ x : U, E x R ↔ E x A ∧ ¬ E x x
def ObjectSubset {U : Type*} (E : U → U → Prop) (B A : U) : Prop :=
  ∀ x : U, E x B → E x A
def toyMem (x y : Bool) : Prop := x = false ∧ y = true

theorem memRestrictSet {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl

theorem restrictSetSubset {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  exact hx.1

theorem russellSelf {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R

theorem russellContradiction {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h

theorem noRussellObject {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR

theorem unrestrictedGivesRussell {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)

theorem unrestrictedImpossible {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex

theorem unrestrictedGivesUniversal {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl

theorem boundedRussellMem {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x

theorem boundedRussellSubset {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1

theorem boundedRussellNoSelf {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR

theorem boundedRussellIff {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h

theorem boundedRussellNotMem {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi

theorem boundedRussellBoth {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR

theorem toyNoSelf (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]

theorem toyBounded : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1

theorem noUniversalGivenBounded {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)

theorem russellDirect {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := TextII.cantorNegOfIff (E R R) hi
  have hp : E R R := hi.mpr hn
  exact hn hp

end TextII

/--
`TextII.restrictSet A P = {x | x ∈ A ∧ P x}`

`A : Set α` を調べる範囲、`P : α → Prop` を絞り込みの条件とします。`hx : x ∈ TextII.restrictSet A P` なら、`hx.1` で `x ∈ A`、`hx.2` で `P x` を取り出せます。
-/
DefinitionDoc TextII.restrictSet as "TextII.restrictSet"

/--
`TextII.smallInts = {x : ℤ | -3 ≤ x ∧ x ≤ 3}`

両端を含む七つの整数の集合です。`x ∈ TextII.smallInts` は `change -3 ≤ x ∧ x ≤ 3` で下端と上端の条件に分けられます。
-/
DefinitionDoc TextII.smallInts as "TextII.smallInts"

/--
`TextII.nonnegativeSmallInts = TextII.restrictSet TextII.smallInts (fun x => 0 ≤ x)`

整数 `x` が入る条件は `(-3 ≤ x ∧ x ≤ 3) ∧ 0 ≤ x` です。所属を否定するには、範囲の条件か非負の条件のどちらかが破れることを示せば十分です。
-/
DefinitionDoc TextII.nonnegativeSmallInts as "TextII.nonnegativeSmallInts"

/--
`TextII.allNonnegativeInts = {x : ℤ | 0 ≤ x}`

`x ∈ TextII.allNonnegativeInts` は `0 ≤ x` と読めます。例えば `4` も入ります。上端を指定しなくても、`x` の型は `ℤ` に決まっています。
-/
DefinitionDoc TextII.allNonnegativeInts as "TextII.allNonnegativeInts"

/--
`TextII.RussellSpec E R = (∀ x, E x R ↔ ¬ E x x)`

`E x y` は「`x` は `y` の元」を表します。この条件だけでは `R` の存在は仮定しません。`hR : TextII.RussellSpec E R` のもとで `hR R` とすると、`R` の自己所属を調べられます。
-/
DefinitionDoc TextII.RussellSpec as "TextII.RussellSpec"

/--
`TextII.Unrestricted E = (∀ P : U → Prop, ∃ R : U, ∀ x, E x R ↔ P x)`

任意の述語 `P` に、その条件を表す対象を一つ要求します。`h : TextII.Unrestricted E` なら `h P` から対象と所属条件を取り出せます。述語全体を量化する高階の表現で、一階の公理図式とは区別します。
-/
DefinitionDoc TextII.Unrestricted as "TextII.Unrestricted"

/--
`TextII.BoundedRussellSpec E A R = (∀ x, E x R ↔ E x A ∧ ¬ E x x)`

`A` の元だけを調べます。`hR : TextII.BoundedRussellSpec E A R` があれば、`(hR x).mp` で所属を二条件に分け、`(hR x).mpr` で戻せます。条件を満たす `R` の存在は別に示すか仮定します。
-/
DefinitionDoc TextII.BoundedRussellSpec as "TextII.BoundedRussellSpec"

/--
`TextII.ObjectSubset E B A = (∀ x, E x B → E x A)`

関係 `E` で「`B ⊆ A`」を表します。`h : TextII.ObjectSubset E B A` と `hx : E x B` から `h x hx : E x A` が得られます。`B` 自身の所属を表す式は `E B A` です。
-/
DefinitionDoc TextII.ObjectSubset as "TextII.ObjectSubset"

/--
`TextII.toyMem x y = (x = false ∧ y = true)`

二つの値 `false`、`true` を順に `∅`、`{∅}` に見立てます。`TextII.toyMem false true` は `⟨rfl, rfl⟩` で示せます。所属を読むための例で、ZFC のすべての公理を満たす模型ではありません。
-/
DefinitionDoc TextII.toyMem as "TextII.toyMem"

/--
`TextII.memRestrictSet A P x : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x`

所属の証明 `hx` を `(TextII.memRestrictSet A P x).mp hx` に渡すと二条件を得ます。所属がゴールなら `apply (TextII.memRestrictSet A P x).mpr` と進めます。
-/
TheoremDoc TextII.memRestrictSet as "TextII.memRestrictSet"

/--
`TextII.restrictSetSubset A P : TextII.restrictSet A P ⊆ A`

条件を加えても元は増えません。`hx : x ∈ TextII.restrictSet A P` から `TextII.restrictSetSubset A P hx` で範囲への所属を得ます。元 `x` は `hx` から推論されます。
-/
TheoremDoc TextII.restrictSetSubset as "TextII.restrictSetSubset"

/--
`TextII.russellSelf E R : TextII.RussellSpec E R → (E R R ↔ ¬ E R R)`

`TextII.russellSelf E R hR` は、全称条件 `hR` に `R` 自身を入れた同値です。順方向に自己所属の証明を渡すと、その否定が返ります。
-/
TheoremDoc TextII.russellSelf as "TextII.russellSelf"

/--
`TextII.russellContradiction E R : TextII.RussellSpec E R → False`

`hR` から `TextII.russellContradiction E R hR` で矛盾を得ます。自己所属を `P` とした `P ↔ ¬ P` に `TextII.cantorNotIffNot` を適用しています。
-/
TheoremDoc TextII.russellContradiction as "TextII.russellContradiction"

/--
`TextII.noRussellObject E : ¬ ∃ R, TextII.RussellSpec E R`

`E : U → U → Prop` をどう決めても、全対象について Russell の条件を満たす `R` はありません。存在を示す仮定 `hex` があれば `TextII.noRussellObject E hex` で矛盾します。
-/
TheoremDoc TextII.noRussellObject as "TextII.noRussellObject"

/--
`TextII.unrestrictedGivesRussell E : TextII.Unrestricted E → ∃ R, TextII.RussellSpec E R`

`h : TextII.Unrestricted E` に述語 `fun x => ¬ E x x` を指定した帰結です。`TextII.unrestrictedGivesRussell E h` は `TextII.noRussellObject E` が否定する存在命題を与えます。
-/
TheoremDoc TextII.unrestrictedGivesRussell as "TextII.unrestrictedGivesRussell"

/--
`TextII.unrestrictedImpossible E : ¬ TextII.Unrestricted E`

すべての条件を対象として表せるという仮定 `h` は、自己所属しないという一条件だけで破綻します。`exact TextII.unrestrictedImpossible E h` で `False` を示せます。
-/
TheoremDoc TextII.unrestrictedImpossible as "TextII.unrestrictedImpossible"

/--
`TextII.unrestrictedGivesUniversal E : TextII.Unrestricted E → ∃ V, ∀ x, E x V`

`h` から `TextII.unrestrictedGivesUniversal E h` で全対象を含む `V` の存在が従います。どの `x` にも成り立つ `x = x` を使った条件付きの結論です。
-/
TheoremDoc TextII.unrestrictedGivesUniversal as "TextII.unrestrictedGivesUniversal"

/--
`TextII.boundedRussellMem E A R x : TextII.BoundedRussellSpec E A R → (E x R ↔ E x A ∧ ¬ E x x)`

`TextII.boundedRussellMem E A R x hR` で `x` の所属条件を得ます。`x` に `R` を指定したときも右辺に `E R A` が残ります。
-/
TheoremDoc TextII.boundedRussellMem as "TextII.boundedRussellMem"

/--
`TextII.boundedRussellSubset E A R : TextII.BoundedRussellSpec E A R → TextII.ObjectSubset E R A`

`TextII.boundedRussellSubset E A R hR x hx` は、`hx : E x R` から `E x A` を取り出します。これは `R` の元ごとの主張です。
-/
TheoremDoc TextII.boundedRussellSubset as "TextII.boundedRussellSubset"

/--
`TextII.boundedRussellNoSelf E A R : TextII.BoundedRussellSpec E A R → ¬ E R R`

`TextII.boundedRussellNoSelf E A R hR` は `R` の自己所属を否定します。`hRR : E R R` から `((hR R).mp hRR).2` で `¬ E R R` が得られるためです。
-/
TheoremDoc TextII.boundedRussellNoSelf as "TextII.boundedRussellNoSelf"

/--
`TextII.boundedRussellIff E A R : TextII.BoundedRussellSpec E A R → E R A → (E R R ↔ ¬ E R R)`

`TextII.boundedRussellIff E A R hR hRA` には追加の証明 `hRA : E R A` が必要です。逆方向で `¬ E R R` と組にすると、`(hR R).mpr` が使えます。
-/
TheoremDoc TextII.boundedRussellIff as "TextII.boundedRussellIff"

/--
`TextII.boundedRussellNotMem E A R : TextII.BoundedRussellSpec E A R → ¬ E R A`

`TextII.boundedRussellNotMem E A R hR` は、絞り込んだ結果 `R` 自身が範囲 `A` に入ることを否定します。`hRA : E R A` を渡すと矛盾が得られます。
-/
TheoremDoc TextII.boundedRussellNotMem as "TextII.boundedRussellNotMem"

/--
`TextII.boundedRussellBoth E A R : TextII.BoundedRussellSpec E A R → TextII.ObjectSubset E R A ∧ ¬ E R A`

`h := TextII.boundedRussellBoth E A R hR` と置くと、`h.1` は `R` の各元の所属を移し、`h.2` は `R` 自身の所属を否定します。
-/
TheoremDoc TextII.boundedRussellBoth as "TextII.boundedRussellBoth"

/--
`TextII.toyNoSelf x : ¬ TextII.toyMem x x`

`x : Bool` のどちらの値でも、自分自身には属しません。`hx : TextII.toyMem x true` に対し、`⟨hx, TextII.toyNoSelf x⟩` で限定条件の右辺を作れます。
-/
TheoremDoc TextII.toyNoSelf as "TextII.toyNoSelf"

/--
`TextII.toyBounded : TextII.BoundedRussellSpec TextII.toyMem true true`

出発点にも結果にも `true` を指定できます。`TextII.toyBounded x` の順方向は、`x` の所属に自己所属の否定を添えます。逆方向は連言の第一成分を返します。
-/
TheoremDoc TextII.toyBounded as "TextII.toyBounded"

/--
`TextII.noUniversalGivenBounded E : (∀ A, ∃ R, TextII.BoundedRussellSpec E A R) → ¬ ∃ V, ∀ x, E x V`

仮定 `hSep` がすべての `A` に対して限定条件を満たす `R` を保証するとき、`TextII.noUniversalGivenBounded E hSep` は普遍集合の存在を否定します。候補 `V` を範囲に選ぶのが要点です。
-/
TheoremDoc TextII.noUniversalGivenBounded as "TextII.noUniversalGivenBounded"

/--
`TextII.russellDirect E R : TextII.RussellSpec E R → False`

`TextII.russellDirect E R hR` は、`hR R` の順方向から自己所属を否定し、逆方向で自己所属を得ます。順方向を扱う `TextII.cantorNegOfIff` だけを補題として使い、排中律を使わずに矛盾を導きます。
-/
TheoremDoc TextII.russellDirect as "TextII.russellDirect"
