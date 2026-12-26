import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 30
Title "非空の集合の中で所属を下り続けられるか"

Introduction "
循環しなくても、`A` のどの元からも所属を一段下りて `A` の中にとどまれるとしたら、正則性と両立するでしょうか。
"

/-- 非空の集合の中で所属を下り続けられるか。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  Hint (strict := true) "`{A}` と共通の元を持たない元を、正則性と非空性から得ましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hFound} {A} {hA} with ⟨x, hxA, hx⟩`"
  rcases hFound A hA with ⟨x, hxA, hx⟩
  Hint (strict := true) "どこからでも下りられるという `{hPred}` を、得た元に使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPred} {x} {hxA} with ⟨y, hyA, hyx⟩`"
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  Hint "`{y}` の二つの所属を、`{hx}` が要求する順に並べましょう。"
  Hint (hidden := true) "入力例　`exact {hx} {y} {hyx} {hyA}`"
  exact hx y hyx hyA

NewTheorem TextII.foundationNoInternalPred
DisabledTheorem TextII.foundationNoInternalPred

Conclusion "
### 証明を振り返る
正則性が与える元 `x` では、`A` の内部に `y ∈ x` となる `y` は存在しません。一方、`hPred` はこの `x` に対してもそのような `y` を与えます。この一段だけで矛盾します。
"
