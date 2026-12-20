# SysV AMD64 register cut points, n in rdi, projected result in rax.
# The adapters, not the original libraries, implement zero trip and wipe.
.text
.macro entry name
.globl \name
.type \name, @function
\name:
    xor %rax, %rax
    test %rdi, %rdi
    jz 1f
    lfence
.endm
.macro finish name
1:
    xor %rdi, %rdi
    xor %rsi, %rsi
    xor %rdx, %rdx
    xor %rcx, %rcx
    xor %r8, %r8
    xor %r9, %r9
    xor %r10, %r10
    xor %r11, %r11
    vzeroall
    ret
.size \name, .-\name
.endm

# awslabs/s2n-bignum 662afc22c16f59e8c75d58b126958dc07be496a3, MIT-0
# bignum_montmul_p256 final conditional selection. CF from bit 63 of rsi.
entry aurora_p256_select
    vmovq %r12, %xmm0
    vmovq %r13, %xmm1
    vmovq %r14, %xmm2
    vmovq %r15, %xmm3
    add %rsi, %rsi
    cmovb %rcx, %r12
    cmovb %rdx, %r13
    cmovb %r9, %r14
    cmovb %r11, %r15
    mov %r12, %rax
    xor %r13, %rax
    xor %r14, %rax
    xor %r15, %rax
    vmovq %xmm0, %r12
    vmovq %xmm1, %r13
    vmovq %xmm2, %r14
    vmovq %xmm3, %r15
finish aurora_p256_select

# word_divstep59 packed update
entry aurora_divstep59_update
    xor %r8, %r9
    xor %r8, %rsi
    mov %rsi, %rax
finish aurora_divstep59_update

# formosa-crypto/formosa-libjade c9d8d2900b3c9fde6b343d297aa939cad3fa618f, CC0-1.0
# asm/mlkem/avx2/mlkem768_avx2_sct.s, lines 6243–6258 and 10327–10329
entry aurora_mlkem768_ntt
	vpsubw	%ymm15, %ymm14, %ymm13
	vpaddw	%ymm14, %ymm15, %ymm14
	vpsubw	%ymm3, %ymm9, %ymm15
	vpaddw	%ymm9, %ymm3, %ymm9
	vpsubw	%ymm12, %ymm5, %ymm3
	vpaddw	%ymm5, %ymm12, %ymm5
	vpsubw	%ymm7, %ymm1, %ymm12
	vpaddw	%ymm1, %ymm7, %ymm1
	vpaddw	%ymm15, %ymm6, %ymm7
	vpsubw	%ymm6, %ymm9, %ymm6
	vpaddw	%ymm13, %ymm8, %ymm9
	vpsubw	%ymm8, %ymm14, %ymm8
	vpaddw	%ymm12, %ymm10, %ymm12
	vpsubw	%ymm10, %ymm1, %ymm10
	vpaddw	%ymm3, %ymm11, %ymm1
	vpsubw	%ymm11, %ymm5, %ymm3
    vmovq %xmm6, %rax
finish aurora_mlkem768_ntt

entry aurora_keccak4x_chi
	vpandn	%ymm8, %ymm10, %ymm13
	vpxor	%ymm0, %ymm13, %ymm13
	vpxor	%ymm6, %ymm13, %ymm0
    vmovq %xmm0, %rax
finish aurora_keccak4x_chi
.section .note.GNU-stack,"",@progbits
