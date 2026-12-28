import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 6
Title "二つの一点集合から単射性を導く"

Introduction "
第5問の等式がすべての `S, T` で成立するとします。`f a = f b` から `a = b` を引き出すには、どんな小さな集合にこの等式を使うとよいでしょうか。
"

/-- 二つの一点集合から単射性を導く。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  Hint "二つの入力と、出力が等しいという仮定から始めます。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "一つ目の入力だけを含む集合を考え、その像に自分の出力が入ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {f} {a} ∈ {f} '' (\{{a}} : Set {α}) := ⟨{a}, Set.mem_singleton_iff.mpr rfl, rfl⟩`"
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  Hint (strict := true) "二つ目の入力だけを含む集合の像にも、同じ出力が入ります。等式の向きに注意しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {f} {a} ∈ {f} '' (\{{b}} : Set {α}) := ⟨{b}, Set.mem_singleton_iff.mpr rfl, {hab}.symm⟩`"
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  Hint (strict := true) "二つの所属をまとめて、像の共通部分への所属にします。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : {f} {a} ∈ {f} '' (\{{a}} : Set {α}) ∩ {f} '' (\{{b}} : Set {α}) := ⟨{ha}, {hb}⟩`"
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  Hint "仮定の等式を右から左に使い、共通部分の像へ移します。"
  Hint (hidden := true) "入力例　`rw [← {h} (\{{a}} : Set {α}) (\{{b}} : Set {α})] at {hy}`"
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  Hint "共通部分から入力を一つ取り出します。ここからは所属だけで十分です。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨x, hx, _⟩`"
  rcases hy with ⟨x, hx, _⟩
  Hint (strict := true) "一つ目の一点集合に入ることを等号に直します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxa : {x} = {a} := Set.mem_singleton_iff.mp {hx}.1`"
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  Hint (strict := true) "二つ目の一点集合についても同じ元の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hxb : {x} = {b} := Set.mem_singleton_iff.mp {hx}.2`"
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  Hint "共通の元を介して二つの入力の等式をつなぎます。"
  Hint (hidden := true) "入力例　`exact {hxa}.symm.trans {hxb}`"
  exact hxa.symm.trans hxb

NewTheorem TextII.reviewImageInterOfInj

Conclusion "
### 紙の証明
`f a = f b` なら、`f a` は `{a}` の像と `{b}` の像の両方に入ります。仮定により `{a} ∩ {b}` の像にも入るので、共通の元 `x` が存在します。`x = a` かつ `x = b` より `a = b` です。
"
