import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 21
Title "全射性：後続段階から一つ戻る"

Introduction "
今度は全射性です。出力 b を固定し、`g b` が第 n + 1 段階にあるとします。第11問の像の定義を一段戻すと、g の単射性を使える等式が見つかりますか。
"

/-- 全射性：後続段階から一つ戻る。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint "像の証人 a とその所属、等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hn} with ⟨a, ha, heq⟩`"
  rcases hn with ⟨a, ha, heq⟩
  Hint "同じ {a} を証人として選びます。"
  Hint (hidden := true) "入力例　`refine ⟨{a}, ?_, ?_⟩`"
  refine ⟨a, ?_, ?_⟩
  Hint "段階 {n} に属するので `A*` に属します。"
  Hint (hidden := true) "入力例　`exact (TextII.sbStarMem {f} {g} {a}).mpr ⟨{n}, {ha}⟩`"
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  Hint "{f} {a} = {b} は {g} の単射性で示せます。"
  Hint (hidden := true) "入力例　`apply {hg}`"
  apply hg
  Hint "像の等号は必要な等号と定義上同じです。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.sbInjective

Conclusion "
### 証明を振り返る
`g b` が Aₙ₊₁ に入るので、Aₙ に `g (f a) = g b` を満たす a があります。g が単射なら `f a = b` です。a は Aₙ に入るので、`A*` の元でもあります。
"
