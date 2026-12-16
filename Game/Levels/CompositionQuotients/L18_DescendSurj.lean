import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 18
Title "商集合を通る写像の全射性"

Introduction "
商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

元の写像が全射なら、合成の最後にある descend も全射です。
"

/-- 商集合を通る写像の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  Hint (strict := true) "この性質 を適用して合成の全射性に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.surjectiveOfComp (TextII.projection {s}) (TextII.descend {s} {f} {h})`"
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  Hint (strict := true) "合成は定義上 {f} と同じなので {hf} を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hf}`"
  exact hf

NewTheorem TextII.factorUnique

Conclusion "
### 証明を振り返る
元の写像で y の原像を一つ選ぶと、その同値類が商集合上の写像で y の原像になります。商を通しても全射性は保たれます。
"
