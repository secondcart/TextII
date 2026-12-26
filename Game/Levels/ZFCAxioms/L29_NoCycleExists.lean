import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 29
Title "所属の二元循環を作る組は存在しない"

Introduction "
第28問は二つの対象を先に固定しました。循環する組がどこかにあるとだけ言われたら、どう使えばよいでしょうか。
"

/-- 所属の二元循環を作る組は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : ¬ ∃ x y : U, E x y ∧ E y x := by
  Hint "循環する組がどこかにあると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの対象を取り出し、所属の連言はそのまま残します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, y, hxy⟩`"
  rcases h with ⟨x, y, hxy⟩
  Hint "第28問の結論に、いま得た二つの対象と所属の連言を渡すと矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.noTwoCycle {E} {hPair} {hFound} {x} {y} {hxy}`"
  exact TextII.noTwoCycle E hPair hFound x y hxy

NewTheorem TextII.noTwoCycleExists
DisabledTheorem TextII.noTwoCycleExists

Conclusion "
### 証明を振り返る
存在の証明を分けると、対象の組と互いの所属が得られます。第28問はどの組に対してもその連言を否定するので、循環する組は存在しません。
"
