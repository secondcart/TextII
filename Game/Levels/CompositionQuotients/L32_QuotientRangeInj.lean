import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 32
Title "補充：商型から像への写像は単射"

Introduction "商写像の全射性で二つの商型の元を代表元で表し、同じ値を取れば同値であるという定義に戻ります。"

/-- 補充：商型から像への写像は単射。 -/
Statement {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  Hint "任意の二つの商型の元と出力の等号を導入します。"
  Hint (hidden := true) "入力例：`intro q r hqr`。変数名は画面に合わせてください。"
  intro q r hqr
  Hint "q の代表元 a を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  Hint "r の代表元 b を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  Hint "出力の等号を代表元の形に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← ha, ← hb] at hqr`。変数名は画面に合わせてください。"
  rw [← ha, ← hb] at hqr
  Hint "目標も代表元の形に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← ha, ← hb]`。変数名は画面に合わせてください。"
  rw [← ha, ← hb]
  Hint (strict := true) "部分型の値の等号を取り出します。"
  Hint (hidden := true) "入力例：`have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr`。変数名は画面に合わせてください。"
  have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr
  Hint "同値性から商型の等号を導きます。"
  Hint (hidden := true) "入力例：`exact Quotient.sound heq`。変数名は画面に合わせてください。"
  exact Quotient.sound heq


Conclusion "同じ値を取る入力は既に商型で同一視されています。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の二つの商型の元と出力の等号を導入します。 Lean：`intro q r hqr`\n2. 仮定を分解し、必要な証人や条件を取り出す。 q の代表元 a を得ます。 Lean：`rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 r の代表元 b を得ます。 Lean：`rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩`\n4. 等式または同値を用いて書き換える。 出力の等号を代表元の形に書き換えます。 Lean：`rw [← ha, ← hb] at hqr`\n5. 等式または同値を用いて書き換える。 目標も代表元の形に書き換えます。 Lean：`rw [← ha, ← hb]`\n6. 後で利用する中間結果を証明する。 部分型の値の等号を取り出します。 Lean：`have heq : f a = f b := congrArg (fun y : Set.range f => y.val) hqr`\n7. 得られた証明を現在の結論に適用する。 同値性から商型の等号を導きます。 Lean：`exact Quotient.sound heq`"
