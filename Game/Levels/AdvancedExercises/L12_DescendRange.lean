import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 12
Title "商型を経由しても像は変わらない"

Introduction "全射性の同値より強い、像そのものの一致を確認します。"

/-- 商型を経由しても像は変わらない。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  Hint "外延性で任意の値の所属を比較します。"
  Hint (hidden := true) "入力例：`ext y`。変数名は画面に合わせてください。"
  ext y
  Hint "二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "商型の原像を取り出します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "存在命題を分解します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x,hx⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x,hx⟩
  Hint "代表元を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "代表元で書き換えます。"
  Hint (hidden := true) "入力例：`rw [← ha] at hx`。変数名は画面に合わせてください。"
  rw [← ha] at hx
  Hint "元の写像の像に属します。"
  Hint (hidden := true) "入力例：`exact ⟨a,hx⟩`。変数名は画面に合わせてください。"
  exact ⟨a,hx⟩
  Hint "逆方向の所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hy`。変数名は画面に合わせてください。"
  intro hy
  Hint "元の原像を取ります。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨a,ha⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨a,ha⟩
  Hint "その同値類を証人にします。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.projection s a,ha⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.projection s a,ha⟩

NewTheorem TextII.descendSurjIff

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 外延性で任意の値の所属を比較します。 Lean：`ext y`\n2. 結論を構成する条件を個別に示す。 二方向に分けます。 Lean：`constructor`\n3. 仮定を置くか、任意の対象を固定する。 商型の原像を取り出します。 Lean：`intro hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 存在命題を分解します。 Lean：`rcases hy with ⟨x,hx⟩`\n5. 仮定を分解し、必要な証人や条件を取り出す。 代表元を取ります。 Lean：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`\n6. 等式または同値を用いて書き換える。 代表元で書き換えます。 Lean：`rw [← ha] at hx`\n7. 得られた証明を現在の結論に適用する。 元の写像の像に属します。 Lean：`exact ⟨a,hx⟩`\n8. 仮定を置くか、任意の対象を固定する。 逆方向の所属を仮定します。 Lean：`intro hy`\n9. 仮定を分解し、必要な証人や条件を取り出す。 元の原像を取ります。 Lean：`rcases hy with ⟨a,ha⟩`\n10. 得られた証明を現在の結論に適用する。 その同値類を証人にします。 Lean：`exact ⟨TextII.projection s a,ha⟩`"
