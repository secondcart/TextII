import Game.Topics.SetFamilies

World "SetFamilies"
Level 27
Title "補充演習：共通部分の定理とDe Morganを再利用する"

Introduction "
区間の例前半と集合族の De Morgan の法則の第二式を組み合わせます。左辺を共通部分の補集合に書き換え、その共通部分が {0} であることを使います。
"

/-- 補充演習：共通部分の定理とDe Morganを再利用する。 -/
Statement : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  Hint (strict := true) "各区間の補集合の和を、共通部分全体の補集合にまとめましょう。De Morgan の法則を逆向きに使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← TextII.complIInter TextII.centeredOpen]`"
  rw [← TextII.complIInter TextII.centeredOpen]
  Hint (strict := true) "原点を中心に縮む開区間すべての共通部分に残るのは 0 だけでした。その等式を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.centeredOpenInter]`"
  rw [TextII.centeredOpenInter]

Conclusion "
### 紙の証明
ある区間の外にあることは、すべての区間に入るわけではないことと同値です。そこで補集合の和を共通部分の補集合に直すと、共通部分が {0} であることから結論が出ます。
"
