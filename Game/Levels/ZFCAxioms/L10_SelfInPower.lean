import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 10
Title "冪集合は元の集合自身を含む"

Introduction "
第9問の包含を冪集合への所属に読み替えると、`A` 自身はどこに入りますか。冪集合公理では、`P` の元の条件を `A` の部分集合であることと定めます。
"

/-- 冪集合は元の集合自身を含む。 -/
Statement {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  Hint (strict := true) "`{hPower}` を `{A}` に使い、冪集合と所属の同値を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPower} {A} with ⟨P, hP⟩`"
  rcases hPower A with ⟨P, hP⟩
  Hint "冪集合 `{P}` と同値 `{hP}` を渡し、最後の所属だけを残します。"
  Hint (hidden := true) "入力例　`refine ⟨{P}, {hP}, ?_⟩`"
  refine ⟨P, hP, ?_⟩
  Hint "`{hP}` のどちらの向きで、`{A}` が `{P}` の元という目標を包含に戻せますか。"
  Hint (hidden := true) "入力例　`apply ({hP} {A}).mpr`"
  apply (hP A).mpr
  Hint "第9問の反射性を `{A}` に適用しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.objectSubsetRefl {E} {A}`"
  exact TextII.objectSubsetRefl E A

NewDefinition TextII.PowerAxiom

NewTheorem TextII.selfInPower
DisabledTheorem TextII.selfInPower

Conclusion "
### 証明を振り返る
冪集合を `P` とすると、`A ∈ P` の条件は `A ⊆ A` です。第9問で確かめたので `A ∈ 𝒫(A)` が分かります。`A ∈ A` を示したわけではありません。

### 紙で考える課題
`A = {∅, {∅}}` とします。`𝒫(A)` の元をすべて書き、`A ∈ 𝒫(A)` を確かめてください。さらに `⋃ A` を求め、二つの操作でどこを一段下り、何を一つの元として扱ったか説明してください。
"
