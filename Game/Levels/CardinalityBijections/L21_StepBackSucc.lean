import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 21
Title "全射性の準備：後続段階から一つ戻る"

Introduction "g(b) が後続段階に属するとき、g の単射性から f(a)=b となる元を取り出せます。"

/-- 全射性の準備：後続段階から一つ戻る。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (n : ℕ) (hn : g b ∈ TextII.sbStage f g (n + 1)) : ∃ a : α, a ∈ TextII.sbStar f g ∧ f a = b := by
  Hint "後続段階を像の形に展開します。"
  Hint (hidden := true) "入力例：`change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn`。変数名は画面に合わせてください。"
  change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn
  Hint "像の証人 a とその所属、等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases hn with ⟨a, ha, heq⟩`。変数名は画面に合わせてください。"
  rcases hn with ⟨a, ha, heq⟩
  Hint "同じ a を証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_, ?_⟩
  Hint "段階 n に属するので A* に属します。"
  Hint (hidden := true) "入力例：`exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩`。変数名は画面に合わせてください。"
  exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩
  Hint "f a = b は g の単射性で示せます。"
  Hint (hidden := true) "入力例：`apply hg`。変数名は画面に合わせてください。"
  apply hg
  Hint "像の等号は必要な等号と定義上同じです。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewTheorem TextII.sbInjective

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 後続段階を像の形に展開します。 Lean：`change g b ∈ (g ∘ f) '' TextII.sbStage f g n at hn`\n2. 仮定を分解し、必要な証人や条件を取り出す。 像の証人 a とその所属、等号を取り出します。 Lean：`rcases hn with ⟨a, ha, heq⟩`\n3. 現在のゴールに対応する証明操作を行う。 同じ a を証人として選びます。 Lean：`refine ⟨a, ?_, ?_⟩`\n4. 得られた証明を現在の結論に適用する。 段階 n に属するので A* に属します。 Lean：`exact (TextII.sbStarMem f g a).mpr ⟨n, ha⟩`\n5. 結論を導く定理の前提を新たな目標とする。 f a = b は g の単射性で示せます。 Lean：`apply hg`\n6. 得られた証明を現在の結論に適用する。 像の等号は必要な等号と定義上同じです。 Lean：`exact heq`"
