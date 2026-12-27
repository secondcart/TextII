import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 8
Title "帰納的集合は 1 と 2 を含む"

Introduction "
0 を含み、どの元についてもその後者を含む集合を「帰納的集合」と呼びます。この二条件だけで 2 まで進めますか。

ここからは対象を集めた集合 `I : Set U` を考えます。`z ∈ I` は Lean の集合への所属、`E x z` は対象どうしの関係です。
"

/-- 帰納的集合は 1 と 2 を含む。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  Hint (strict := true) "帰納性の第一成分から、出発点が `{I}` に入ることを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : {z} ∈ {I} := {hI}.1`"
  have h0 : z ∈ I := hI.1
  Hint (strict := true) "`{hI}` の第二成分を出発点に使います。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {s} {z} ∈ {I} := {hI}.2 {z} {h0}`"
  have h1 : s z ∈ I := hI.2 z h0
  Hint (strict := true) "次は今得た `{h1}` から後者へ進みます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {s} ({s} {z}) ∈ {I} := {hI}.2 ({s} {z}) {h1}`"
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  Hint "1 と 2 の所属を問題の順番に並べます。"
  Hint (hidden := true) "入力例　`exact ⟨{h1}, {h2}⟩`"
  exact ⟨h1, h2⟩

NewDefinition TextII.IsInductiveSet
NewTheorem TextII.firstTwoMem
DisabledTheorem TextII.firstTwoMem

Conclusion "
### 証明を振り返る
`hI.1` が 0 の所属を与えます。`hI.2` を一度使うと 1、もう一度使うと 2 の所属が得られます。出発点と次へ進む規則の両方を使いました。
"
