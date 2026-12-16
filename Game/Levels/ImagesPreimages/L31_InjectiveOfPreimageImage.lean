import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 31
Title "すべての像の逆像の等号から単射性"

Introduction "
像と逆像の包含の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。
"

/-- すべての像の逆像の等号から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  Hint (strict := true) "二つの入力と出力の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a} を証人にすると {b} は {a} の一点集合の像の逆像に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {b} ∈ {f} ⁻¹' ({f} '' (\{{a}} : Set {α})) := ⟨{a}, rfl, {hab}⟩`"
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  Hint (strict := true) "すべての集合についての等号を {a} の一点集合に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h} \{{a}}] at {hb}`"
  rw [h {a}] at hb
  Hint (strict := true) "{b} = {a} の向きを逆にして {a} = {b} を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact (Set.mem_singleton_iff.mp {hb}).symm`"
  exact (Set.mem_singleton_iff.mp hb).symm

Conclusion "
### 証明を振り返る
同じ値に写る二元の一方で一点集合を作ります。像の逆像には他方も入るので、もとの一点集合に戻るなら二元は一致します。
"
