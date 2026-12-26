import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 13
Title "分出で Russell の条件を使う"

Introduction "
第12問の条件を「自分自身に属さない」に替えると、第22回の Russell の議論から、包含のほかにどんな結論が得られるでしょうか。
"

/-- 分出で Russell の条件を使う。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : TextII.SeparationFor E (fun x => ¬ E x x)) (A : U) : ∃ R : U, TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint (strict := true) "`{hSep}` の条件はすでに決まっています。範囲を指定して対象と同値を受け取りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨R, hR⟩`"
  rcases hSep A with ⟨R, hR⟩
  Hint "絞り込んで得た `{R}` を候補とします。"
  Hint (hidden := true) "入力例　`refine ⟨{R}, ?_⟩`"
  refine ⟨R, ?_⟩
  Hint "第22回第21問の `TextII.boundedRussellBoth` に、`{hR}` の同値を渡せます。"
  Hint (hidden := true) "入力例　`exact TextII.boundedRussellBoth {E} {A} {R} {hR}`"
  exact TextII.boundedRussellBoth E A R hR

NewTheorem TextII.separationRussell
DisabledTheorem TextII.separationRussell

Conclusion "
### 紙の証明
`A` の中で自分自身に属さない元を分出し、その結果を `R` とします。分出の条件から `R ⊆ A` です。もし `R ∈ A` なら、`R` 自身を代入して `R ∈ R ↔ R ∉ R` を得るので矛盾します。したがって `R ∉ A` です。ここで分出が保証したのは、範囲を `A` に限った `R` の存在です。
"
