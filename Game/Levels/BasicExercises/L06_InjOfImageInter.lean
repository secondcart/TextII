import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 6
Title "演習28.3-B：像の等式から単射性"

Introduction "全称命題にどの集合を代入すると元の等号が得られるでしょうか。ここが演習28.3の核心です。"

/-- 演習28.3-B：像の等式から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  Hint "単射性の定義から始めます。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "aだけの集合の像に属する証明を作ります。"
  Hint (hidden := true) "入力例：`have ha : f a ∈ f '' (\\{a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩`。変数名は画面に合わせてください。"
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  Hint (strict := true) "同じ値に写るためbだけの集合の像にも属します。"
  Hint (hidden := true) "入力例：`have hb : f a ∈ f '' (\\{b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩`。変数名は画面に合わせてください。"
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  Hint (strict := true) "二つの像の共通部分に属することを示します。"
  Hint (hidden := true) "入力例：`have hy : f a ∈ f '' (\\{a} : Set α) ∩ f '' (\\{b} : Set α) := ⟨ha, hb⟩`。変数名は画面に合わせてください。"
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  Hint "全称命題を一元集合に適用し、逆向きに書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h (\\{a} : Set α) (\\{b} : Set α)] at hy`。変数名は画面に合わせてください。"
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  Hint "共通部分に属する原像を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx, _⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx, _⟩
  Hint (strict := true) "一元集合への所属を等号に直します。"
  Hint (hidden := true) "入力例：`have hxa : x = a := Set.mem_singleton_iff.mp hx.1`。変数名は画面に合わせてください。"
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  Hint (strict := true) "もう一方も等号に直します。"
  Hint (hidden := true) "入力例：`have hxb : x = b := Set.mem_singleton_iff.mp hx.2`。変数名は画面に合わせてください。"
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  Hint "等号をつなぎます。"
  Hint (hidden := true) "入力例：`exact hxa.symm.trans hxb`。変数名は画面に合わせてください。"
  exact hxa.symm.trans hxb

NewTheorem TextII.reviewImageInterOfInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 単射性の定義から始めます。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 aだけの集合の像に属する証明を作ります。 Lean：`have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩`\n3. 後で利用する中間結果を証明する。 同じ値に写るためbだけの集合の像にも属します。 Lean：`have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩`\n4. 後で利用する中間結果を証明する。 二つの像の共通部分に属することを示します。 Lean：`have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩`\n5. 等式または同値を用いて書き換える。 全称命題を一元集合に適用し、逆向きに書き換えます。 Lean：`rw [← h ({a} : Set α) ({b} : Set α)] at hy`\n6. 仮定を分解し、必要な証人や条件を取り出す。 共通部分に属する原像を取り出します。 Lean：`rcases hy with ⟨x, hx, _⟩`\n7. 後で利用する中間結果を証明する。 一元集合への所属を等号に直します。 Lean：`have hxa : x = a := Set.mem_singleton_iff.mp hx.1`\n8. 後で利用する中間結果を証明する。 もう一方も等号に直します。 Lean：`have hxb : x = b := Set.mem_singleton_iff.mp hx.2`\n9. 得られた証明を現在の結論に適用する。 等号をつなぎます。 Lean：`exact hxa.symm.trans hxb`"
