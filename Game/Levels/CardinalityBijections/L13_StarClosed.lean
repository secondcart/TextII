import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 13
Title "A* は合成写像について閉じている"

Introduction "所属する段階 n を取り出し、次の段階 n+1 に移ることを証明します。"

/-- A* は合成写像について閉じている。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  Hint "所属する段階 n を取り出します。"
  Hint (hidden := true) "入力例：`rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  Hint "和集合への所属を存在命題に変換します。"
  Hint (hidden := true) "入力例：`apply (TextII.sbStarMem f g (g (f a))).mpr`。変数名は画面に合わせてください。"
  apply (TextII.sbStarMem f g (g (f a))).mpr
  Hint "次の段階を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨n + 1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n + 1, ?_⟩
  Hint "次の段階の定義を展開します。"
  Hint (hidden := true) "入力例：`change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n`。変数名は画面に合わせてください。"
  change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n
  Hint "像の証人は元の入力 a です。"
  Hint (hidden := true) "入力例：`exact ⟨a, hn, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨a, hn, rfl⟩

NewTheorem TextII.sbStarMem

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 所属する段階 n を取り出します。 Lean：`rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩`\n2. 結論を導く定理の前提を新たな目標とする。 和集合への所属を存在命題に変換します。 Lean：`apply (TextII.sbStarMem f g (g (f a))).mpr`\n3. 現在のゴールに対応する証明操作を行う。 次の段階を選びます。 Lean：`refine ⟨n + 1, ?_⟩`\n4. 定義上等しい具体的な式に読み替える。 次の段階の定義を展開します。 Lean：`change g (f a) ∈ (g ∘ f) '' TextII.sbStage f g n`\n5. 得られた証明を現在の結論に適用する。 像の証人は元の入力 a です。 Lean：`exact ⟨a, hn, rfl⟩`"
