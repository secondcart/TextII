import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 8
Title "同じ値なら同値という条件から単射性"

Introduction "講座の Quotient.inductionOn による証明と同じく代表元を取ります。ゲームでは既習の商写像の全射性を利用します。"

/-- 同じ値なら同値という条件から単射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  Hint "商型の二元と値の等号を取ります。"
  Hint (hidden := true) "入力例：`intro x y hxy`。変数名は画面に合わせてください。"
  intro x y hxy
  Hint "商写像の全射性から第一の代表元を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "第二の代表元を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective s y with ⟨b,hb⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  Hint "値の等号を代表元に関する式へ直します。"
  Hint (hidden := true) "入力例：`rw [← ha, ← hb] at hxy`。変数名は画面に合わせてください。"
  rw [← ha, ← hb] at hxy
  Hint "目標も代表元の同値類の等号に直します。"
  Hint (hidden := true) "入力例：`rw [← ha, ← hb]`。変数名は画面に合わせてください。"
  rw [← ha, ← hb]
  Hint "代表元の値についての等号に戻します。"
  Hint (hidden := true) "入力例：`change f a = f b at hxy`。変数名は画面に合わせてください。"
  change f a = f b at hxy
  Hint "仮定から同値関係を得て同値類の等号にします。"
  Hint (hidden := true) "入力例：`exact Quotient.sound (hf a b hxy)`。変数名は画面に合わせてください。"
  exact Quotient.sound (hf a b hxy)

NewTheorem TextII.descendInjForward

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 商型の二元と値の等号を取ります。 Lean：`intro x y hxy`\n2. 仮定を分解し、必要な証人や条件を取り出す。 商写像の全射性から第一の代表元を取ります。 Lean：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 第二の代表元を取ります。 Lean：`rcases TextII.projectionSurjective s y with ⟨b,hb⟩`\n4. 等式または同値を用いて書き換える。 値の等号を代表元に関する式へ直します。 Lean：`rw [← ha, ← hb] at hxy`\n5. 等式または同値を用いて書き換える。 目標も代表元の同値類の等号に直します。 Lean：`rw [← ha, ← hb]`\n6. 定義上等しい具体的な式に読み替える。 代表元の値についての等号に戻します。 Lean：`change f a = f b at hxy`\n7. 得られた証明を現在の結論に適用する。 仮定から同値関係を得て同値類の等号にします。 Lean：`exact Quotient.sound (hf a b hxy)`"
