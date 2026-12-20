import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 31
Title "すべての像の逆像の等号から単射性"

Introduction "
第30問の逆を示します。どの集合でも往復すると元に戻ると仮定します。出力が同じ a と b を比べるには、この仮定をどんな小さな集合に使えばよいでしょうか。
"

/-- すべての像の逆像の等号から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  Hint "二つの入力と出力の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "一方の入力だけを含む集合を作りましょう。もう一方も像の逆像に入ることをどう示せますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {b} ∈ {f} ⁻¹' ({f} '' (\{{a}} : Set {α})) := ⟨{a}, rfl, {hab}⟩`"
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  Hint "すべての集合についての等号を {a} の一点集合に適用します。"
  Hint (hidden := true) "入力例　`rw [{h} \{{a}}] at {hb}`"
  rw [h {a}] at hb
  Hint "{b} = {a} の向きを逆にして {a} = {b} を得ます。"
  Hint (hidden := true) "入力例　`exact (Set.mem_singleton_iff.mp {hb}).symm`"
  exact (Set.mem_singleton_iff.mp hb).symm

Conclusion "
### 証明を振り返る
同じ値に写る二元の一方で一点集合を作ります。像の逆像には他方も入るので、もとの一点集合に戻るなら二元は一致します。

### 紙で考える課題

第30・31問から、すべての S で `f ⁻¹' (f '' S) = S` が成り立つことと単射性が同値だと説明しましょう。今度はすべての T で `f '' (f ⁻¹' T) = T` が成り立つことと、どの性質が同値でしょうか。両方向の証明を考えてください。
"
