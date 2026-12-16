import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 21
Title "全射性の準備：後続段階から一つ戻る"

Introduction "
出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。
"

/-- 全射性の準備：後続段階から一つ戻る。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint (strict := true) "像の証人 a とその所属、等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hn} with ⟨a, ha, heq⟩`"
  rcases hn with ⟨a, ha, heq⟩
  Hint (strict := true) "同じ {a} を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_, ?_⟩`"
  refine ⟨a, ?_, ?_⟩
  Hint (strict := true) "段階 {n} に属するので A* に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.sbStarMem {f} {g} {a}).mpr ⟨{n}, {ha}⟩`"
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  Hint (strict := true) "{f} {a} = {b} は {g} の単射性で示せます。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hg}`"
  apply hg
  Hint (strict := true) "像の等号は必要な等号と定義上同じです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.sbInjective

Conclusion "
### 証明を振り返る
次の段階は直前の段階を g ∘ f で写した像です。そこに属する元には必ず一段前の出発点があり、その点も A* に属します。
"
