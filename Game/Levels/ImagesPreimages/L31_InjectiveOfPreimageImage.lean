import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 31
Title "すべての像の逆像の等号から単射性"

Introduction "演習15.4の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。"

/-- すべての像の逆像の等号から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  Hint "二つの入力と出力の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "a を証人にすると b は a の一点集合の像の逆像に属します。"
  Hint (hidden := true) "入力例：`have hb : b ∈ f ⁻¹' (f '' (\\{a} : Set α)) := ⟨a, rfl, hab⟩`。変数名は画面に合わせてください。"
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  Hint "すべての集合についての等号を a の一点集合に適用します。"
  Hint (hidden := true) "入力例：`rw [h \\{a}] at hb`。変数名は画面に合わせてください。"
  rw [h {a}] at hb
  Hint "b = a の向きを逆にして a = b を得ます。"
  Hint (hidden := true) "入力例：`exact (Set.mem_singleton_iff.mp hb).symm`。変数名は画面に合わせてください。"
  exact (Set.mem_singleton_iff.mp hb).symm


Conclusion "集合の等号による単射性の特徴付けができました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を仮定します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 a を証人にすると b は a の一点集合の像の逆像に属します。 Lean：`have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩`\n3. 等式または同値を用いて書き換える。 すべての集合についての等号を a の一点集合に適用します。 Lean：`rw [h {a}] at hb`\n4. 得られた証明を現在の結論に適用する。 b = a の向きを逆にして a = b を得ます。 Lean：`exact (Set.mem_singleton_iff.mp hb).symm`"
