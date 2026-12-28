import Game.Levels.AdvancedExercises.L01_ProductCross
import Game.Levels.AdvancedExercises.L02_DiagonalTwoMembers
import Game.Levels.AdvancedExercises.L03_DiagonalTwoMissing
import Game.Levels.AdvancedExercises.L04_ProductMapNotSurj
import Game.Levels.AdvancedExercises.L05_ProductMapUnitSurj
import Game.Levels.AdvancedExercises.L06_ReviewDescendMk
import Game.Levels.AdvancedExercises.L07_DescendInjForward
import Game.Levels.AdvancedExercises.L08_DescendInjBackward
import Game.Levels.AdvancedExercises.L09_DescendInjIff
import Game.Levels.AdvancedExercises.L10_DescendSurjForward
import Game.Levels.AdvancedExercises.L11_DescendSurjIff
import Game.Levels.AdvancedExercises.L12_DescendRange
import Game.Levels.AdvancedExercises.L13_ReviewRangeFiber
import Game.Levels.AdvancedExercises.L14_ReviewQuotientRangeInj
import Game.Levels.AdvancedExercises.L15_ReviewQuotientRangeSurj
import Game.Levels.AdvancedExercises.L16_ReviewQuotientRangeBijective
import Game.Levels.AdvancedExercises.L17_QuotientRangeEquivValue
import Game.Levels.AdvancedExercises.L18_ListToFiniteSetSurj
import Game.Levels.AdvancedExercises.L19_ReviewListCountable
import Game.Levels.AdvancedExercises.L20_ReviewFinsetCountable
import Game.Levels.AdvancedExercises.L21_FiniteSubsetRoundtrip
import Game.Levels.AdvancedExercises.L22_FiniteSubsetToFinsetInj
import Game.Levels.AdvancedExercises.L23_FiniteSubsetsCountable
import Game.Levels.AdvancedExercises.L24_LineToPlaneInj
import Game.Levels.AdvancedExercises.L25_ReviewRatEnumeration
import Game.Levels.AdvancedExercises.L26_RatEnumSurj
import Game.Levels.AdvancedExercises.L27_RatIndexBetween
import Game.Levels.AdvancedExercises.L28_PsiBitFalse
import Game.Levels.AdvancedExercises.L29_PsiBitTrue
import Game.Levels.AdvancedExercises.L30_PsiNeOfLt
import Game.Levels.AdvancedExercises.L31_PsiInj
import Game.Levels.AdvancedExercises.L32_InterleaveEven
import Game.Levels.AdvancedExercises.L33_InterleaveOdd
import Game.Levels.AdvancedExercises.L34_InterleaveInj
import Game.Levels.AdvancedExercises.L35_PsiPairInj
import Game.Levels.AdvancedExercises.L36_PlaneToLineInj
import Game.Levels.AdvancedExercises.L37_PlaneLineSameSize

World "AdvancedExercises"
Title "第29回　発展演習：可算性と濃度"
Introduction "
平面の点は直線の点より多いのでしょうか。二つの座標を一つの実数に記録するなら、異なる点を取り違えないために、どんな工夫が要るでしょうか。

二点の成分を組み替えたり、同じ値を取る入力をまとめたり、リストの順序を忘れたりしてみます。操作の前の情報をどこまで復元できるかに注目してください。最後に、有理数との比較を使って平面の点を区別します。

第20回「非可算集合」から進めます。第28回「基本演習」は別の復習コースなので、どちらから取り組んでも構いません。
"
Conclusion "
### 平面と直線の点は一対一に対応します

横軸に直線を置けば、直線から平面への単射ができます。逆向きには、二つの座標をそれぞれ有理数との比較列にして、二本の列を交互に並べ、第20回の三進級数で一つの実数にしました。異なる座標は間にある有理数で区別でき、元の列は偶数位置と奇数位置から読み戻せます。

この三進級数の値は `[0, 1]` に収まるので、`TextII.planeToLine` 自体は全射になりません。それでも両方向の単射がそろえば、第18回の Schröder–Bernstein の定理から全単射の存在が分かります。ここで比べたのは点の濃度です。距離や連続性を保つという結論は含みません。

### 直積にすると何が増えるか

直積では二点の第一成分と第二成分を自由に組み合わせられます。対角線上の二点だけを残したいのに、座標の候補を別々に集めて直積を作ると、対角線の外の点まで入ってしまいます。

### 商を通しても残る情報

同値な入力で同じ値を取る写像を考えました。商型上で単射になる必要十分条件は、逆に同じ値を取る入力が必ず同値であることです。全射性は商型を通す前後で変わりません。同じ値の入力を一つの類にまとめ、終域を像に絞ると、第16回の「商集合と像の全単射」が得られます。

### 有限部分集合を数える

可算な型のリスト全体から `Finset` へは全射があり、有限部分集合全体から `Finset` へは単射があります。この二つの向きを使い分けて有限部分集合全体の可算性を示しました。自然数の部分集合をすべて許すと、第20回の対角線論法により非可算になります。

### 排中律と選択

第25問で有理数の列挙の存在を示し、第26問では `Classical.choose` で一つ選んだ列の全射性を確認しました。第19回第56問のように列挙を式で指定すれば、この選択を省けます。比較列 `ψ` の定義と第31問の `lt_trichotomy` では実数の大小を扱いました。任意の実数を比べる一般の計算手順はなく、Lean の実数の順序には古典論理が使われています。

第18問でも任意の型の等号判定を古典論理で補いました。第17・37問で全単射から逆写像を作る `Equiv.ofBijective` は古典的選択を使います。これらはこの実装での使い方です。

### TextII を終えて

「どの入力にも」「ある入力が」という量化の読み分けから、単射と全射を使って無限集合の大きさを比べるところまで来ました。最後に、平面から直線への単射の証明を逆にたどってみてください。一つの実数の等号から、二つの座標の等号まで、どの段階で何を読み戻せたでしょうか。
"
