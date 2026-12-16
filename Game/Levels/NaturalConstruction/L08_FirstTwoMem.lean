import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 8
Title "帰納的集合は1と2を含む"

Introduction "
ここからは対象同士の所属 E と通常の Lean の部分集合への所属を区別します。I は Set U です。
"

/-- 帰納的集合は1と2を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  Hint (strict := true) "帰納的集合は0を含みます。途中で使う `{z} ∈ {I}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : {z} ∈ {I} := {hI}.1`"
  have h0 : z ∈ I := hI.1
  Hint (strict := true) "後者についての閉性を使います。途中で使う `{s} {z} ∈ {I}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {s} {z} ∈ {I} := {hI}.2 {z} {h0}`"
  have h1 : s z ∈ I := hI.2 z h0
  Hint (strict := true) "閉性をもう一度使います。途中で使う `{s} ({s} {z}) ∈ {I}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {s} ({s} {z}) ∈ {I} := {hI}.2 ({s} {z}) {h1}`"
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  Hint (strict := true) "目標は `{s} {z} ∈ {I} ∧ {s} ({s} {z}) ∈ {I}` です。二つの結果をまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{h1}, {h2}⟩`"
  exact ⟨h1, h2⟩

NewDefinition TextII.IsInductiveSet
NewTheorem TextII.oneSubsetTwo

Conclusion "
### 証明を振り返る
帰納的集合は 0 を含み、元の後者も含みます。閉性を一回使うと 1、もう一回使うと 2 が得られます。
"
