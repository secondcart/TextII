import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 6
Title "像の等式から単射性"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

全称命題にどの集合を代入すると元の等号が得られるでしょうか。ここがこの問題の核心です。
"

/-- 像の等式から単射性。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  Hint (strict := true) "単射性の定義から始めます。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "aだけの集合の像に属する証明を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {f} {a} ∈ {f} '' (\{{a}} : Set {α}) := ⟨{a}, Set.mem_singleton_iff.mpr rfl, rfl⟩`"
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  Hint (strict := true) "同じ値に写るためbだけの集合の像にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {f} {a} ∈ {f} '' (\{{b}} : Set {α}) := ⟨{b}, Set.mem_singleton_iff.mpr rfl, {hab}.symm⟩`"
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  Hint (strict := true) "二つの像の共通部分に属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hy : {f} {a} ∈ {f} '' (\{{a}} : Set {α}) ∩ {f} '' (\{{b}} : Set {α}) := ⟨{ha}, {hb}⟩`"
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  Hint (strict := true) "全称命題を一元集合に適用し、逆向きに書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h} (\{{a}} : Set {α}) (\{{b}} : Set {α})] at {hy}`"
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  Hint (strict := true) "共通部分に属する原像を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx, _⟩`"
  rcases hy with ⟨x, hx, _⟩
  Hint (strict := true) "一元集合への所属を等号に直します。途中で使う `{x} = {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxa : {x} = {a} := Set.mem_singleton_iff.mp {hx}.1`"
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  Hint (strict := true) "もう一方も等号に直します。途中で使う `{x} = {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hxb : {x} = {b} := Set.mem_singleton_iff.mp {hx}.2`"
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  Hint (strict := true) "目標は `{a} = {b}` です。等号をつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hxa}.symm.trans {hxb}`"
  exact hxa.symm.trans hxb

NewTheorem TextII.reviewImageInterOfInj

Conclusion "
### 紙の証明
f(a) = f(b) とする。一点集合 {a}, {b} の像は共通の値を含む。仮定の等式により、その値には二つの一点集合の共通部分に原像がある。この原像は a にも b にも等しいから a = b である。
"
