.intel_syntax noprefix
.text
.macro wipe result_hi=0
    xor rdi, rdi
    xor rsi, rsi
    .if !\result_hi
    xor rdx, rdx
    .endif
    xor rcx, rcx
    xor r8, r8
    xor r9, r9
    xor r10, r10
    xor r11, r11
    vzeroall
    ret
.endm

.globl aurora_gf64_vpclmul_x86_64
.type aurora_gf64_vpclmul_x86_64, @function
aurora_gf64_vpclmul_x86_64:
    vmovq xmm0, rdi
    vmovq xmm1, rsi
    vpclmulqdq xmm0, xmm0, xmm1, 0
    vpsrldq xmm1, xmm0, 8
    vpsrlq xmm2, xmm1, 60
    vpsrlq xmm3, xmm1, 61
    vpxor xmm1, xmm1, xmm2
    vpxor xmm1, xmm1, xmm3
    vpsllq xmm2, xmm1, 1
    vpsllq xmm3, xmm1, 3
    vpsllq xmm4, xmm1, 4
    vpxor xmm0, xmm0, xmm1
    vpxor xmm0, xmm0, xmm2
    vpxor xmm0, xmm0, xmm3
    vpxor xmm0, xmm0, xmm4
    vmovq rax, xmm0
    wipe
.size aurora_gf64_vpclmul_x86_64, .-aurora_gf64_vpclmul_x86_64

# (r9:r8:rcx:rax) += rdx * (hi:lo). CF propagates the low
# halves and OF independently propagates the high halves.
.macro addmul lo, hi
    xor r11, r11
    vmovq r10, \lo
    mulx rdi, rsi, r10
    adcx rax, rsi
    adox rcx, rdi
    vmovq r10, \hi
    mulx rdi, rsi, r10
    adcx rcx, rsi
    adox r8, rdi
    adcx r8, r11
    adox r9, r11
    adcx r9, r11
.endm

.macro cios digit
    vmovq rdx, \digit
    addmul xmm0, xmm1
    mov rdx, rax
    vmovq r10, xmm6
    mulx rdi, rdx, r10
    addmul xmm4, xmm5
    mov rax, rcx
    mov rcx, r8
    mov r8, r9
    mov r9, r11
.endm

# Register convention: A = rsi:rdi, B = rcx:rdx, M = r9:r8,
# -1/M mod 2^64 in r10. Returns Z in rdx:rax.
.globl aurora_s2n_montmul2_x86_64
.type aurora_s2n_montmul2_x86_64, @function
aurora_s2n_montmul2_x86_64:
    vmovq xmm0, rdi
    vmovq xmm1, rsi
    vmovq xmm2, rdx
    vmovq xmm3, rcx
    vmovq xmm4, r8
    vmovq xmm5, r9
    vmovq xmm6, r10
    xor rax, rax
    xor rcx, rcx
    xor r8, r8
    xor r9, r9
    cios xmm2
    cios xmm3
    vmovq r10, xmm4
    vmovq r11, xmm5
    mov rsi, rax
    mov rdi, rcx
    sub rax, r10
    sbb rcx, r11
    sbb r8, 0
    cmovb rax, rsi
    cmovb rcx, rdi
    mov rdx, rcx
    wipe 1
.size aurora_s2n_montmul2_x86_64, .-aurora_s2n_montmul2_x86_64

# Independent variable-trip regression for the loop certificate.
.globl aurora_s2n_montmul_x86_64
.type aurora_s2n_montmul_x86_64, @function
aurora_s2n_montmul_x86_64:
    mov r9, rdx
    mov rax, rdi
    test rcx, rcx
    jz .Lexit
.Lloop:
    mov rdx, rax
    mulx r10, rdi, rsi
    mov rdx, rdi
    mulx r11, rax, r8
    mov rdx, rax
    mulx r11, rax, r9
    xor rdx, rdx
    adcx rdi, rax
    adox r10, r11
    adcx r10, rdx
    adox rdx, rdx
    mov rax, r10
    adc rdx, 0
    sub rax, r9
    sbb rdx, 0
    cmovb rax, r10
    dec rcx
    jnz .Lloop
.Lexit:
    wipe
.size aurora_s2n_montmul_x86_64, .-aurora_s2n_montmul_x86_64
.section .note.GNU-stack,"",@progbits
