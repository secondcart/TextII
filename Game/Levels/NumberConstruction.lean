import Game.Levels.NumberConstruction.L01_IntPairExample
import Game.Levels.NumberConstruction.L02_IntRelRefl
import Game.Levels.NumberConstruction.L03_IntRelSymm
import Game.Levels.NumberConstruction.L04_IntRelTrans
import Game.Levels.NumberConstruction.L05_IntMkEqOfRel
import Game.Levels.NumberConstruction.L06_IntRelOfMkEq
import Game.Levels.NumberConstruction.L07_IntExampleOne
import Game.Levels.NumberConstruction.L08_IntExampleTwo
import Game.Levels.NumberConstruction.L09_IntAddRespect
import Game.Levels.NumberConstruction.L10_IntAddMk
import Game.Levels.NumberConstruction.L11_IntAddFive
import Game.Levels.NumberConstruction.L12_IntMulLeft
import Game.Levels.NumberConstruction.L13_IntMulPairComm
import Game.Levels.NumberConstruction.L14_IntMulRespect
import Game.Levels.NumberConstruction.L15_IntMulMk
import Game.Levels.NumberConstruction.L16_IntNegRespect
import Game.Levels.NumberConstruction.L17_IntNegMk
import Game.Levels.NumberConstruction.L18_FracDen
import Game.Levels.NumberConstruction.L19_RatRelRefl
import Game.Levels.NumberConstruction.L20_RatRelSymm
import Game.Levels.NumberConstruction.L21_RatRelTrans
import Game.Levels.NumberConstruction.L22_HalfEq
import Game.Levels.NumberConstruction.L23_RawRatFirst
import Game.Levels.NumberConstruction.L24_RawRatSecond
import Game.Levels.NumberConstruction.L25_RawRatNotTrans
import Game.Levels.NumberConstruction.L26_RatAddLeft
import Game.Levels.NumberConstruction.L27_RatAddRight
import Game.Levels.NumberConstruction.L28_RatAddRespect
import Game.Levels.NumberConstruction.L29_RatMulLeft
import Game.Levels.NumberConstruction.L30_RatMulRight
import Game.Levels.NumberConstruction.L31_RatMulRespect
import Game.Levels.NumberConstruction.L32_RatAddHalf
import Game.Levels.NumberConstruction.L33_RatMulHalf
import Game.Levels.NumberConstruction.L34_ConstCauchy
import Game.Levels.NumberConstruction.L35_SeqRelRefl
import Game.Levels.NumberConstruction.L36_SeqRelSymm
import Game.Levels.NumberConstruction.L37_HalfErrorBound
import Game.Levels.NumberConstruction.L38_SeqRelTrans
import Game.Levels.NumberConstruction.L39_SeqMkEq
import Game.Levels.NumberConstruction.L40_RecipSmall
import Game.Levels.NumberConstruction.L41_NearOneCauchy
import Game.Levels.NumberConstruction.L42_NearOneRel
import Game.Levels.NumberConstruction.L43_NearOneSame
import Game.Levels.NumberConstruction.L44_ConstNotRel
import Game.Levels.NumberConstruction.L45_RationalCutNonempty
import Game.Levels.NumberConstruction.L46_RationalCutProper
import Game.Levels.NumberConstruction.L47_RationalCutDownward
import Game.Levels.NumberConstruction.L48_RationalCutLarger
import Game.Levels.NumberConstruction.L49_RationalCutIsCut
import Game.Levels.NumberConstruction.L50_CutTwoLarger
import Game.Levels.NumberConstruction.L51_ClosedRayNotCut
import Game.Levels.NumberConstruction.L52_SqrtCutNonempty
import Game.Levels.NumberConstruction.L53_SqrtCutProper
import Game.Levels.NumberConstruction.L54_SqrtCutDownward
import Game.Levels.NumberConstruction.L55_SqrtStepDiff
import Game.Levels.NumberConstruction.L56_SqrtStepSquare
import Game.Levels.NumberConstruction.L57_SqrtStepLarger
import Game.Levels.NumberConstruction.L58_SqrtStepBelow
import Game.Levels.NumberConstruction.L59_SqrtCutLarger
import Game.Levels.NumberConstruction.L60_SqrtCutIsCut
import Game.Levels.NumberConstruction.L61_SqrtCutUpper
import Game.Levels.NumberConstruction.L62_SqrtStepAbove
import Game.Levels.NumberConstruction.L63_SqrtCutNoSup
import Game.Levels.NumberConstruction.L64_NatToMyIntInj
import Game.Levels.NumberConstruction.L65_IntToMyRatInj
import Game.Levels.NumberConstruction.L66_RatToMyRealInj

World "NumberConstruction"
Title "第26回　整数・有理数・実数の構成"
Introduction "
第25回で作った自然数だけでは、2 から 5 を引いた答えを書けません。引き算の答えや、0 でない数で割った答えを表すには、どんなものを新しい数と見ればよいでしょうか。

まず自然数の組で整数を、次に整数の組で有理数を表します。同じ数に何通りもの書き方があるので、計算の前に書き方を替えても答えが変わらない理由を調べます。

最後は、平方が 2 になる数をまだ持っていない有理数の世界で、その数に近づく様子や、その数より小さい側をどう表せるか考えます。証人を自分で選んだ場合は、入力例と異なる途中の式でヒントが出ないことがあります。
"
Conclusion "
### 差と比を組で表す
整数を表す (a, b) と (c, d) は、交差和が等しいとき、つまり a + d = b + c のときに同値です。例えば (2, 5) は (0, 3) と同じ −3 を表します。分数では交差積 ad = bc を比べます。分母が 0 の組を許すと (0, 0) がどの組ともつながり、推移性が崩れます。非零の分母なら第21問の消去が使えます。

### 代表元を替えても計算できる理由
二つの入力を同値な組に替えても、和や積の結果が同値なら、結果の類は一つに決まります。`Quotient.liftOn₂` には、代表元で計算する規則と、この取り替えを保証する証明を渡しました。

### 数列で近づく方法と切断で境界を表す方法
有理 Cauchy 列は、同じ番号の項の差が 0 に近づくとき同じ実数を表します。Dedekind 切断では境界より小さい有理数を集めます。第63問では、平方が 2 になる有理数はないと仮定しました。√2 の切断には上界がありますが、有理数の中には最小の上界がありません。

### もとの数を区別する
自然数 n は (n, 0) の類、整数 a は分母 1 の分数の類、有理数 q は定数列の類に送れます。三つの写像はいずれも単射です。第64〜66問ではそれぞれ Lean の `ℕ`、`ℤ`、`ℚ` から、今回作った型への写像を調べました。

### 排中律と選択公理
第54・59・63問の `by_cases` と第61・66問の `by_contra` が扱うのは、判定できる有理数の比較や等号です。これらには一般の排中律を仮定せずに済みます。商型では `Quot.sound` を使い、各類から代表元を一斉に選ぶ必要もありません。ただし Lean で使った補題までたどると、`TextII.sqrtCutNoSup` などの依存先には `Classical.choice` も現れます。

[第27回「構造として数学を見る」](../structureisomorphisms) では、全単射が演算や順序も保つかを調べます。第26回と第27回の両方を終えると、[第28回「基本演習」](../basicexercises) に進めます。
"
