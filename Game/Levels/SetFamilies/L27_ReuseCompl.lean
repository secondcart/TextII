import Game.Topics.SetFamilies

World "SetFamilies"
Level 27
Title "補充演習：共通部分の定理とDe Morganを再利用する"

Introduction "
第19問の区間の共通部分と第22問の共通部分の補集合の法則を組み合わせます。左辺を共通部分の補集合に書き換え、その共通部分が一点集合であることを使います。
"

/-- 補充演習：共通部分の定理とDe Morganを再利用する。 -/
Statement : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  Hint "各区間の補集合の和を、共通部分全体の補集合にまとめましょう。De Morgan の法則を逆向きに使います。"
  Hint (hidden := true) "入力例　`rw [← TextII.complIInter TextII.centeredOpen]`"
  rw [← TextII.complIInter TextII.centeredOpen]
  Hint "原点を中心に縮む開区間すべての共通部分に残るのは 0 だけでした。その等式を使います。"
  Hint (hidden := true) "入力例　`rw [TextII.centeredOpenInter]`"
  rw [TextII.centeredOpenInter]

Conclusion "
### 紙の証明
ある区間の外にあることは、すべての区間に入るわけではないことと同値です。そこで補集合の和を共通部分の補集合に直すと、共通部分が {0} であることから結論が出ます。第22問の `TextII.complIInter` と第19問の `TextII.centeredOpenInter` を再利用するため、両定理を通じて排中律に依存します。
"
