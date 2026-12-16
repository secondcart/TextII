import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 10
Title "0、1、2だけの集合は帰納的でない"

Introduction "
帰納的な集合は 0 を含み、ある元を含めばその後者も含みます。最初の数個だけを集めた集合に、この規則を適用してみましょう。

途中で `TextII.twoOf z s ∈ {z, TextII.oneOf z s, TextII.twoOf z s}` が分かると、どの条件に使えるでしょうか。
"

/-- 0、1、2だけの集合は帰納的でない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  Hint (strict := true) "この集合が帰納的だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hI`"
  intro hI
  Hint (strict := true) "2 は集合の元です。途中で使う `TextII.twoOf {z} {s} ∈ \{{z}, TextII.oneOf {z} {s}, TextII.twoOf {z} {s}}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : TextII.twoOf {z} {s} ∈ (\{{z}, TextII.oneOf {z} {s}, TextII.twoOf {z} {s}} : Set {U}) := by simp`"
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by simp
  Hint (strict := true) "後者の閉性から3も属することになります。"
  Hint (hidden := true) (strict := true) "入力例　`have h3 : TextII.threeOf {z} {s} ∈ (\{{z}, TextII.oneOf {z} {s}, TextII.twoOf {z} {s}} : Set {U}) := {hI}.2 (TextII.twoOf {z} {s}) {h2}`"
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  Hint (strict := true) "前問の非所属に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.threeNotMember {E} {z} {s} {hz} {hs} {hNo} {h3}`"
  exact TextII.threeNotMember E z s hz hs hNo h3

NewTheorem TextII.threeNotMember

Conclusion "
### 紙の証明
この集合が帰納的なら、2 を含むのでその後者 3 も含む。しかし 0, 1, 2 はすべて 3 の元であり、3 がそのどれかに等しいと 3 が自分自身に属してしまう。自己所属を禁じる仮定に反する。
"
