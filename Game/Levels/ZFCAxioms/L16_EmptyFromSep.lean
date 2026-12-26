import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 16
Title "一つの集合から空集合を作る"

Introduction "
出発点 `A` の中身が分からなくても、そこから一つも元を残さずに分出できるでしょうか。今回は `x ≠ x` を条件にします。
"

/-- 一つの集合から空集合を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "`{A}` で分出して、できた対象と所属の同値を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨e, he⟩`"
  rcases hSep A with ⟨e, he⟩
  Hint "`{e}` が空性の条件を満たすことを示しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{e}, ?_⟩`"
  refine ⟨e, ?_⟩
  Hint "空性の定義に沿って、ある対象が `{e}` に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "`{he}` の順方向から得られる二条件のうち、反射律と両立しない方に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : {x} ≠ {x} := (({he} {x}).mp {hx}).2`"
  have hn : x ≠ x := ((he x).mp hx).2
  Hint "`{hn}` は等式の否定です。どの等式を渡すと矛盾しますか。"
  Hint (hidden := true) "入力例　`exact {hn} rfl`"
  exact hn rfl

NewTheorem TextII.emptyExistsFromSeparation
DisabledTheorem TextII.emptyExistsFromSeparation

Conclusion "
### 証明を振り返る
`x ≠ x` は、どの `x` についても反射律に反します。`A` が空でも空でなくても元は一つも残りません。第3問で扱った空性を満たす対象の存在が、ここで示せました。
"
